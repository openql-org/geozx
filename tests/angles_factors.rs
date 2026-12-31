// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::*;
#[test]
fn unwrapped_angle_arithmetic_checks_range_and_keeps_rotation_periods() {
    let a = RationalAngle::new(6, -3).unwrap();
    assert_eq!((a.numerator(), a.denominator()), (-2, 1));
    assert_eq!(a.phase().unwrap(), RationalPhase::ZERO);
    assert_eq!(a.half().unwrap(), RationalAngle::new(-1, 1).unwrap());
    assert_eq!(
        RationalAngle::new(1, 3).unwrap().half().unwrap(),
        RationalAngle::new(1, 6).unwrap()
    );
    assert_eq!(
        RationalAngle::new(0, i128::MIN).unwrap(),
        RationalAngle::ZERO
    );
    assert_eq!(
        RationalAngle::new(i128::MIN, i128::MIN).unwrap(),
        RationalAngle::new(1, 1).unwrap()
    );
    assert_eq!(RationalAngle::new(1, 0), Err(Error::ZeroDenominator));
    assert_eq!(
        RationalAngle::new(i128::MIN, -1),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalAngle::new(1, i128::MIN),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalAngle::new(i128::MIN, 1).unwrap().negated(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalAngle::new(1, i128::MAX).unwrap().half(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalAngle::new(1, i128::MAX).unwrap().phase(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalAngle::new(1, 3)
            .unwrap()
            .checked_add(RationalAngle::new(1, 6).unwrap())
            .unwrap(),
        RationalAngle::new(1, 2).unwrap()
    );
    assert_eq!(
        RationalAngle::new(i128::MAX, 1)
            .unwrap()
            .checked_add(RationalAngle::new(1, 1).unwrap()),
        Err(Error::ArithmeticOverflow)
    );
}
#[test]
fn global_factors_are_exact_without_expanding_large_powers() {
    assert_eq!(GlobalFactor::default(), GlobalFactor::ONE);
    let factor = GlobalFactor {
        sqrt2_power: 100000,
        phase: RationalPhase::new(1, 3).unwrap(),
    };
    assert_eq!(factor.conjugate().conjugate(), factor);
    assert_eq!(factor.to_cyclotomic8(), Err(Error::UnsupportedPhase));
    let factor = GlobalFactor {
        sqrt2_power: 100000,
        phase: RationalPhase::ZERO,
    };
    assert_eq!(factor.to_cyclotomic8(), Err(Error::ArithmeticOverflow));
    assert_eq!(
        GlobalFactor {
            sqrt2_power: -1,
            phase: RationalPhase::ZERO
        }
        .to_cyclotomic8()
        .unwrap(),
        Cyclotomic8::inv_sqrt_two()
    );
    assert_eq!(
        GlobalFactor {
            sqrt2_power: 254,
            phase: RationalPhase::new(1, 1).unwrap()
        }
        .to_cyclotomic8()
        .unwrap(),
        Cyclotomic8::integer(i128::MIN)
    );
    assert_eq!(
        GlobalFactor {
            sqrt2_power: 254,
            phase: RationalPhase::ZERO
        }
        .to_cyclotomic8(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        GlobalFactor {
            sqrt2_power: i128::MIN,
            phase: RationalPhase::ZERO
        }
        .to_cyclotomic8(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        GlobalFactor {
            sqrt2_power: i128::MAX,
            phase: RationalPhase::ZERO
        }
        .checked_mul(GlobalFactor {
            sqrt2_power: 1,
            phase: RationalPhase::ZERO
        }),
        Err(Error::ArithmeticOverflow)
    );
}
