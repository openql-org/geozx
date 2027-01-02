// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact OpenQASM 2 parameter expressions: rational numbers and rational multiples of pi.
use super::{Token, syntax};
use crate::{Error, RationalAngle as A, Result};
use std::collections::BTreeMap;

/// `value`, or `value * pi`. Zero has both forms.
#[derive(Debug, Clone, Copy)]
struct Quantity {
    value: A,
    pi: bool,
}
fn product(a: A, numerator: i128, denominator: i128) -> Result<A> {
    // Reducing each cross pair first avoids needless intermediate overflow.
    let left = A::new(a.numerator(), denominator)?;
    let right = A::new(numerator, a.denominator())?;
    let multiply = |x: i128, y: i128| x.checked_mul(y).ok_or(Error::ArithmeticOverflow);
    A::new(
        multiply(left.numerator(), right.numerator())?,
        multiply(left.denominator(), right.denominator())?,
    )
}
struct Parser<'a> {
    tokens: &'a [Token],
    at: usize,
    names: &'a BTreeMap<String, A>,
}
impl<'a> Parser<'a> {
    fn peek(&self) -> &'a str {
        self.tokens.get(self.at).map_or("", |t| t.text.as_str())
    }
    fn error(&self) -> Error {
        let last = self.tokens.last();
        let token = self.tokens.get(self.at).or(last);
        syntax(token.map_or(0, |t| t.offset))
    }
    fn sum(&mut self) -> Result<Quantity> {
        let mut left = self.term()?;
        while let sign @ ("+" | "-") = self.peek() {
            self.at += 1;
            let mut right = self.term()?;
            if sign == "-" {
                right.value = right.value.negated()?;
            }
            if left.value == A::ZERO {
                left = right;
            } else if right.value != A::ZERO {
                if left.pi != right.pi {
                    return Err(Error::UnsupportedQasm);
                }
                left.value = left.value.checked_add(right.value)?;
            }
        }
        Ok(left)
    }
    fn term(&mut self) -> Result<Quantity> {
        let mut left = self.factor()?;
        while let operator @ ("*" | "/") = self.peek() {
            self.at += 1;
            let right = self.factor()?;
            let (n, d) = (right.value.numerator(), right.value.denominator());
            left = if operator == "*" {
                if left.pi && right.pi {
                    return Err(Error::UnsupportedQasm);
                }
                Quantity {
                    value: product(left.value, n, d)?,
                    pi: left.pi || right.pi,
                }
            } else {
                // pi/pi is rational; a number divided by pi is not representable.
                if right.pi && !left.pi {
                    return Err(Error::UnsupportedQasm);
                }
                Quantity {
                    value: product(left.value, d, n)?,
                    pi: left.pi && !right.pi,
                }
            };
        }
        Ok(left)
    }
    fn factor(&mut self) -> Result<Quantity> {
        let mut negative = false;
        while let sign @ ("+" | "-") = self.peek() {
            negative ^= sign == "-";
            self.at += 1;
        }
        let text = self.peek();
        let first = text.bytes().next().unwrap_or(0);
        let mut result = if text == "(" {
            self.at += 1;
            let inner = self.sum()?;
            if self.peek() != ")" {
                return Err(self.error());
            }
            inner
        } else if first.is_ascii_digit() {
            Quantity {
                value: decimal(text).ok_or(Error::UnsupportedQasm)?,
                pi: false,
            }
        } else if let Some(&value) = self.names.get(text) {
            Quantity { value, pi: true }
        } else if text == "pi" {
            Quantity {
                value: A::new(1, 1)?,
                pi: true,
            }
        } else if first.is_ascii_alphabetic() {
            // Functions such as sin, and unbound names.
            return Err(Error::UnsupportedQasm);
        } else {
            return Err(self.error());
        };
        self.at += 1;
        if negative {
            result.value = result.value.negated()?;
        }
        Ok(result)
    }
}
/// Decimal digits with at most one point, as an exact rational number.
fn decimal(text: &str) -> Option<A> {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits: i128 = format!("{whole}{fraction}").parse().ok()?;
    let scale = 10i128.checked_pow(u32::try_from(fraction.len()).ok()?)?;
    A::new(digits, scale).ok()
}
/// Evaluate an angle in units of pi. Nonzero plain numbers are radians that no
/// rational multiple of pi equals, so they are unsupported rather than rounded.
pub(super) fn angle(tokens: &[Token], names: &BTreeMap<String, A>) -> Result<A> {
    // Whitespace and comments separate lexical atoms, which are never fused.
    let atom = |token: &Token| {
        token.text.as_bytes()[0].is_ascii_alphanumeric() || token.text.starts_with('_')
    };
    for pair in tokens.windows(2) {
        if atom(&pair[0]) && atom(&pair[1]) {
            return Err(syntax(pair[1].offset));
        }
    }
    // Bounds the recursion in nested parentheses.
    if tokens.iter().filter(|t| t.text == "(").count() > 64 {
        return Err(Error::QasmLimit(None));
    }
    let mut parser = Parser {
        tokens,
        at: 0,
        names,
    };
    let result = parser.sum()?;
    if parser.at != tokens.len() {
        return Err(parser.error());
    }
    if !result.pi && result.value != A::ZERO {
        return Err(Error::UnsupportedQasm);
    }
    Ok(result.value)
}
