// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Explicit approximate complex contraction; never an implicit exact fallback.
use crate::{
    Cyclotomic8, Error, EvaluationLimits, GlobalFactor, Graph, RationalPhase, Result,
    contraction::Coefficient,
};
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex64 {
    pub re: f64,
    pub im: f64,
}
impl Complex64 {
    pub const ZERO: Self = Self { re: 0., im: 0. };
    pub const ONE: Self = Self { re: 1., im: 0. };
    pub fn new(re: f64, im: f64) -> Result<Self> {
        if !re.is_finite() || !im.is_finite() {
            return Err(Error::NumericalOverflow);
        }
        Ok(Self { re, im })
    }
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        Self::new(
            self.re * rhs.re - self.im * rhs.im,
            self.re * rhs.im + self.im * rhs.re,
        )
    }
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        Self::new(self.re + rhs.re, self.im + rhs.im)
    }
}
// For opposite-sign a and k/sqrt(2), use the exact integer numerator
// (2*a*a-k*k)/(2*a-k*sqrt(2)) rather than subtract rounded large floats.
fn component(a: i128, b: i128, d: i128, subtract: bool) -> Result<f64> {
    let integer = if subtract {
        b.checked_sub(d)
    } else {
        b.checked_add(d)
    };
    let k = match integer {
        Some(value) => value as f64,
        None if subtract => b as f64 - d as f64,
        None => b as f64 + d as f64,
    };
    let x = a as f64;
    let y = k * std::f64::consts::FRAC_1_SQRT_2;
    let direct = x + y;
    if x * y < 0. {
        let numerator = integer.and_then(|integer| {
            a.checked_mul(a)
                .and_then(|square| square.checked_mul(2))
                .and_then(|square| {
                    integer
                        .checked_mul(integer)
                        .and_then(|other| square.checked_sub(other))
                })
        });
        if let Some(numerator) = numerator {
            return Ok(numerator as f64 / (2. * x - k * std::f64::consts::SQRT_2));
        }
        if direct.abs() <= 32. * f64::EPSILON * (x.abs() + y.abs()) {
            return Err(Error::NumericalPrecisionLoss);
        }
    }
    Ok(direct)
}
fn scaled_component(value: f64, scale: f64) -> Result<f64> {
    let scaled = value * scale;
    if value != 0. && scaled == 0. {
        return Err(Error::NumericalOverflow);
    }
    Ok(scaled)
}
impl Coefficient for Complex64 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    fn from_phase(phase: RationalPhase) -> Result<Self> {
        let angle = std::f64::consts::PI * (phase.numerator() as f64 / phase.denominator() as f64);
        Self::new(angle.cos(), angle.sin())
    }
    fn from_scalar(value: Cyclotomic8) -> Result<Self> {
        let scale = 2f64.powf(-(value.exponent() as f64));
        if scale == 0. && value != Cyclotomic8::ZERO {
            return Err(Error::NumericalOverflow);
        }
        let [a, b, c, d] = value.coefficients();
        Self::new(
            scaled_component(component(a, b, d, true)?, scale)?,
            scaled_component(component(c, b, d, false)?, scale)?,
        )
    }
    fn with_factor(self, factor: GlobalFactor) -> Result<Self> {
        self.checked_mul(factor.to_complex()?)
    }
    fn inv_sqrt_two() -> Self {
        Self {
            re: std::f64::consts::FRAC_1_SQRT_2,
            im: 0.,
        }
    }
    fn checked_neg(self) -> Result<Self> {
        Self::new(-self.re, -self.im)
    }
    fn checked_add(self, rhs: Self) -> Result<Self> {
        Self::checked_add(self, rhs)
    }
    fn checked_sub(self, rhs: Self) -> Result<Self> {
        Self::new(self.re - rhs.re, self.im - rhs.im)
    }
    fn checked_mul(self, rhs: Self) -> Result<Self> {
        Self::checked_mul(self, rhs)
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct ComplexMatrix {
    inputs: usize,
    outputs: usize,
    data: Vec<Complex64>,
}
impl ComplexMatrix {
    pub fn inputs(&self) -> usize {
        self.inputs
    }
    pub fn outputs(&self) -> usize {
        self.outputs
    }
    pub fn data(&self) -> &[Complex64] {
        &self.data
    }
    pub fn get(&self, row: usize, column: usize) -> Option<Complex64> {
        let rows = 1usize.checked_shl(u32::try_from(self.outputs).ok()?)?;
        let columns = 1usize.checked_shl(u32::try_from(self.inputs).ok()?)?;
        if row >= rows || column >= columns {
            return None;
        }
        self.data.get(row * columns + column).copied()
    }
    pub(crate) fn multiply(&mut self, factor: Complex64) -> Result<()> {
        for value in &mut self.data {
            *value = value.checked_mul(factor)?;
        }
        Ok(())
    }
}
impl GlobalFactor {
    pub fn to_complex(self) -> Result<Complex64> {
        let scale = 2f64.powf(self.sqrt2_power as f64 / 2.);
        if scale == 0. || !scale.is_finite() {
            return Err(Error::NumericalOverflow);
        }
        Complex64::from_phase(self.phase)?.checked_mul(Complex64 { re: scale, im: 0. })
    }
}
pub fn evaluate_complex(graph: &Graph, limits: EvaluationLimits) -> Result<ComplexMatrix> {
    let (inputs, outputs, data) = crate::contraction::evaluate_coeff::<Complex64>(graph, limits)?;
    Ok(ComplexMatrix {
        inputs,
        outputs,
        data,
    })
}
