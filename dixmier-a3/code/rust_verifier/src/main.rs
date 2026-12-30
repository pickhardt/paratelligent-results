use std::collections::BTreeMap;
use std::fmt;
use std::process::ExitCode;

const N_VARS: usize = 3;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Rational {
    numerator: i128,
    denominator: i128,
}

impl Rational {
    const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    fn new(mut numerator: i128, mut denominator: i128) -> Self {
        assert_ne!(denominator, 0, "zero rational denominator");
        if numerator == 0 {
            return Self::ZERO;
        }
        if denominator < 0 {
            numerator = numerator
                .checked_neg()
                .expect("rational numerator sign overflow");
            denominator = denominator
                .checked_neg()
                .expect("rational denominator sign overflow");
        }
        let common = gcd(checked_abs(numerator), denominator);
        Self {
            numerator: numerator / common,
            denominator: denominator / common,
        }
    }

    fn integer(value: i128) -> Self {
        Self::new(value, 1)
    }

    fn is_zero(self) -> bool {
        self.numerator == 0
    }

    fn plus(self, other: Self) -> Self {
        let common_denominator = gcd(self.denominator, other.denominator);
        let self_multiplier = other.denominator / common_denominator;
        let other_multiplier = self.denominator / common_denominator;
        let left = self
            .numerator
            .checked_mul(self_multiplier)
            .expect("rational addition overflow");
        let right = other
            .numerator
            .checked_mul(other_multiplier)
            .expect("rational addition overflow");
        let numerator = left.checked_add(right).expect("rational addition overflow");
        let denominator = self
            .denominator
            .checked_mul(self_multiplier)
            .expect("rational denominator overflow");
        Self::new(numerator, denominator)
    }

    fn negated(self) -> Self {
        Self::new(
            self.numerator
                .checked_neg()
                .expect("rational negation overflow"),
            self.denominator,
        )
    }

    fn times(self, other: Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::ZERO;
        }

        // Cross-cancel before multiplication to keep intermediate values small.
        let cancel_left = gcd(checked_abs(self.numerator), other.denominator);
        let cancel_right = gcd(checked_abs(other.numerator), self.denominator);
        let numerator = (self.numerator / cancel_left)
            .checked_mul(other.numerator / cancel_right)
            .expect("rational multiplication overflow");
        let denominator = (self.denominator / cancel_right)
            .checked_mul(other.denominator / cancel_left)
            .expect("rational denominator overflow");
        Self::new(numerator, denominator)
    }

    fn divided_by(self, other: Self) -> Self {
        assert!(!other.is_zero(), "division by zero rational");
        self.times(Self::new(other.denominator, other.numerator))
    }

    fn pow(self, mut exponent: u32) -> Self {
        let mut base = self;
        let mut result = Self::ONE;
        while exponent != 0 {
            if exponent & 1 == 1 {
                result = result.times(base);
            }
            exponent >>= 1;
            if exponent != 0 {
                base = base.times(base);
            }
        }
        result
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator == 1 {
            write!(formatter, "{}", self.numerator)
        } else {
            write!(formatter, "{}/{}", self.numerator, self.denominator)
        }
    }
}

fn checked_abs(value: i128) -> i128 {
    value.checked_abs().expect("i128::MIN is not supported")
}

fn gcd(mut left: i128, mut right: i128) -> i128 {
    debug_assert!(left >= 0 && right >= 0);
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Polynomial {
    terms: BTreeMap<[u16; N_VARS], Rational>,
}

impl Polynomial {
    fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    fn constant(coefficient: Rational) -> Self {
        let mut terms = BTreeMap::new();
        if !coefficient.is_zero() {
            terms.insert([0; N_VARS], coefficient);
        }
        Self { terms }
    }

    fn integer(value: i128) -> Self {
        Self::constant(Rational::integer(value))
    }

    fn variable(index: usize) -> Self {
        assert!(index < N_VARS);
        let mut exponent = [0; N_VARS];
        exponent[index] = 1;
        let mut terms = BTreeMap::new();
        terms.insert(exponent, Rational::ONE);
        Self { terms }
    }

    fn plus(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (&exponent, &coefficient) in &other.terms {
            let sum = terms
                .get(&exponent)
                .copied()
                .unwrap_or(Rational::ZERO)
                .plus(coefficient);
            if sum.is_zero() {
                terms.remove(&exponent);
            } else {
                terms.insert(exponent, sum);
            }
        }
        Self { terms }
    }

    fn negated(&self) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(&exponent, &coefficient)| (exponent, coefficient.negated()))
                .collect(),
        }
    }

    fn minus(&self, other: &Self) -> Self {
        self.plus(&other.negated())
    }

    fn times(&self, other: &Self) -> Self {
        let mut terms = BTreeMap::new();
        for (&left_exponent, &left_coefficient) in &self.terms {
            for (&right_exponent, &right_coefficient) in &other.terms {
                let exponent = std::array::from_fn(|index| {
                    left_exponent[index]
                        .checked_add(right_exponent[index])
                        .expect("polynomial exponent overflow")
                });
                let product = left_coefficient.times(right_coefficient);
                let coefficient = terms
                    .get(&exponent)
                    .copied()
                    .unwrap_or(Rational::ZERO)
                    .plus(product);
                if coefficient.is_zero() {
                    terms.remove(&exponent);
                } else {
                    terms.insert(exponent, coefficient);
                }
            }
        }
        Self { terms }
    }

    fn scaled(&self, scalar: Rational) -> Self {
        if scalar.is_zero() {
            return Self::zero();
        }
        Self {
            terms: self
                .terms
                .iter()
                .map(|(&exponent, &coefficient)| (exponent, coefficient.times(scalar)))
                .collect(),
        }
    }

    fn divided_by(&self, scalar: Rational) -> Self {
        assert!(!scalar.is_zero(), "polynomial division by zero");
        Self {
            terms: self
                .terms
                .iter()
                .map(|(&exponent, &coefficient)| (exponent, coefficient.divided_by(scalar)))
                .collect(),
        }
    }

    fn pow(&self, mut exponent: u32) -> Self {
        let mut base = self.clone();
        let mut result = Self::integer(1);
        while exponent != 0 {
            if exponent & 1 == 1 {
                result = result.times(&base);
            }
            exponent >>= 1;
            if exponent != 0 {
                base = base.times(&base);
            }
        }
        result
    }

    fn differentiate(&self, variable: usize) -> Self {
        assert!(variable < N_VARS);
        let mut terms = BTreeMap::new();
        for (&exponent, &coefficient) in &self.terms {
            if exponent[variable] != 0 {
                let mut derivative_exponent = exponent;
                derivative_exponent[variable] -= 1;
                let derivative_coefficient =
                    coefficient.times(Rational::integer(exponent[variable].into()));
                terms.insert(derivative_exponent, derivative_coefficient);
            }
        }
        Self { terms }
    }

    fn evaluate(&self, point: &[Rational; N_VARS]) -> Rational {
        self.terms
            .iter()
            .fold(Rational::ZERO, |sum, (exponent, coefficient)| {
                let term = (0..N_VARS).fold(*coefficient, |product, variable| {
                    product.times(point[variable].pow(exponent[variable].into()))
                });
                sum.plus(term)
            })
    }

    fn is_constant(&self, value: Rational) -> bool {
        self == &Self::constant(value)
    }

    fn term_count(&self) -> usize {
        self.terms.len()
    }
}

type Matrix = [[Polynomial; N_VARS]; N_VARS];
type VectorField = [Polynomial; N_VARS];

fn determinant_2(
    top_left: &Polynomial,
    top_right: &Polynomial,
    bottom_left: &Polynomial,
    bottom_right: &Polynomial,
) -> Polynomial {
    top_left
        .times(bottom_right)
        .minus(&top_right.times(bottom_left))
}

fn minor_determinant(matrix: &Matrix, skipped_row: usize, skipped_column: usize) -> Polynomial {
    let rows: Vec<_> = (0..N_VARS).filter(|&row| row != skipped_row).collect();
    let columns: Vec<_> = (0..N_VARS)
        .filter(|&column| column != skipped_column)
        .collect();
    determinant_2(
        &matrix[rows[0]][columns[0]],
        &matrix[rows[0]][columns[1]],
        &matrix[rows[1]][columns[0]],
        &matrix[rows[1]][columns[1]],
    )
}

fn determinant_3(matrix: &Matrix) -> Polynomial {
    let first = matrix[0][0].times(&minor_determinant(matrix, 0, 0));
    let second = matrix[0][1].times(&minor_determinant(matrix, 0, 1));
    let third = matrix[0][2].times(&minor_determinant(matrix, 0, 2));
    first.minus(&second).plus(&third)
}

fn inverse_3(matrix: &Matrix, determinant: Rational) -> Matrix {
    // (M^-1)_(row,column) = cofactor(M)_(column,row) / det(M).
    std::array::from_fn(|row| {
        std::array::from_fn(|column| {
            let cofactor = minor_determinant(matrix, column, row);
            let signed = if (row + column) % 2 == 0 {
                cofactor
            } else {
                cofactor.negated()
            };
            signed.divided_by(determinant)
        })
    })
}

fn matrix_product(left: &Matrix, right: &Matrix) -> Matrix {
    std::array::from_fn(|row| {
        std::array::from_fn(|column| {
            (0..N_VARS).fold(Polynomial::zero(), |sum, inner| {
                sum.plus(&left[row][inner].times(&right[inner][column]))
            })
        })
    })
}

fn identity_matrix() -> Matrix {
    std::array::from_fn(|row| {
        std::array::from_fn(|column| Polynomial::integer(i128::from(row == column)))
    })
}

fn apply_vector_field(field: &VectorField, polynomial: &Polynomial) -> Polynomial {
    (0..N_VARS).fold(Polynomial::zero(), |sum, variable| {
        sum.plus(&field[variable].times(&polynomial.differentiate(variable)))
    })
}

fn vector_field_commutator(left: &VectorField, right: &VectorField) -> VectorField {
    // [sum a_k partial_k, sum b_k partial_k]
    //   = sum_j (D_left(b_j) - D_right(a_j)) partial_j.
    std::array::from_fn(|component| {
        apply_vector_field(left, &right[component])
            .minus(&apply_vector_field(right, &left[component]))
    })
}

fn candidate_polynomials() -> [Polynomial; N_VARS] {
    let x = Polynomial::variable(0);
    let y = Polynomial::variable(1);
    let z = Polynomial::variable(2);
    let xy = x.times(&y);
    let t = Polynomial::integer(1).plus(&xy);
    let four_plus_three_xy = Polynomial::integer(4).plus(&xy.scaled(Rational::integer(3)));

    let f1 = t
        .pow(3)
        .times(&z)
        .plus(&y.pow(2).times(&t).times(&four_plus_three_xy));
    let f2 = y
        .plus(&x.times(&t.pow(2)).times(&z).scaled(Rational::integer(3)))
        .plus(
            &x.times(&y.pow(2))
                .times(&four_plus_three_xy)
                .scaled(Rational::integer(3)),
        );
    let f3 = x
        .scaled(Rational::integer(2))
        .minus(&x.pow(2).times(&y).scaled(Rational::integer(3)))
        .minus(&x.pow(3).times(&z));
    [f1, f2, f3]
}

fn jacobian(polynomials: &[Polynomial; N_VARS]) -> Matrix {
    std::array::from_fn(|row| std::array::from_fn(|column| polynomials[row].differentiate(column)))
}

fn derivative_images(inverse_jacobian: &Matrix) -> [VectorField; N_VARS] {
    // D_i is column i of J^-1.
    std::array::from_fn(|index| {
        std::array::from_fn(|component| inverse_jacobian[component][index].clone())
    })
}

struct ComputedCertificate {
    coordinate_images: [Polynomial; N_VARS],
    jacobian: Matrix,
    inverse_jacobian: Matrix,
    derivative_images: [VectorField; N_VARS],
}

fn compute_certificate() -> Result<ComputedCertificate, String> {
    let coordinate_images = candidate_polynomials();
    let jacobian = jacobian(&coordinate_images);
    let determinant = determinant_3(&jacobian);
    let expected_determinant = Rational::integer(-2);
    if !determinant.is_constant(expected_determinant) {
        return Err(format!(
            "det(J_F) was not -2; sparse result: {determinant:?}"
        ));
    }
    let inverse_jacobian = inverse_3(&jacobian, expected_determinant);
    let derivative_images = derivative_images(&inverse_jacobian);
    Ok(ComputedCertificate {
        coordinate_images,
        jacobian,
        inverse_jacobian,
        derivative_images,
    })
}

#[derive(Debug)]
struct VerificationReport {
    coordinate_term_counts: [usize; N_VARS],
    inverse_term_counts: [[usize; N_VARS]; N_VARS],
    collision_image: [Rational; N_VARS],
}

fn verify() -> Result<VerificationReport, String> {
    let certificate = compute_certificate()?;
    let identity = identity_matrix();

    let left_inverse = matrix_product(&certificate.jacobian, &certificate.inverse_jacobian);
    if left_inverse != identity {
        return Err("J_F * J_F^-1 != I_3".to_owned());
    }
    let right_inverse = matrix_product(&certificate.inverse_jacobian, &certificate.jacobian);
    if right_inverse != identity {
        return Err("J_F^-1 * J_F != I_3".to_owned());
    }

    let mixed_commutators: Matrix = std::array::from_fn(|row| {
        std::array::from_fn(|column| {
            apply_vector_field(
                &certificate.derivative_images[row],
                &certificate.coordinate_images[column],
            )
        })
    });
    if mixed_commutators != identity {
        return Err("[D_i, f_j] != delta_ij for at least one pair".to_owned());
    }

    let zero_field: VectorField = std::array::from_fn(|_| Polynomial::zero());
    for left in 0..N_VARS {
        for right in (left + 1)..N_VARS {
            if vector_field_commutator(
                &certificate.derivative_images[left],
                &certificate.derivative_images[right],
            ) != zero_field
            {
                return Err(format!("[D_{}, D_{}] != 0", left + 1, right + 1));
            }
        }
    }

    let points = [
        [Rational::ZERO, Rational::ZERO, Rational::new(-1, 4)],
        [Rational::ONE, Rational::new(-3, 2), Rational::new(13, 2)],
        [
            Rational::integer(-1),
            Rational::new(3, 2),
            Rational::new(13, 2),
        ],
    ];
    for left in 0..points.len() {
        for right in (left + 1)..points.len() {
            if points[left] == points[right] {
                return Err("collision inputs are not pairwise distinct".to_owned());
            }
        }
    }

    let expected_image = [Rational::new(-1, 4), Rational::ZERO, Rational::ZERO];
    for (index, point) in points.iter().enumerate() {
        let image = std::array::from_fn(|coordinate| {
            certificate.coordinate_images[coordinate].evaluate(point)
        });
        if image != expected_image {
            return Err(format!(
                "collision point {} mapped to {image:?}, not {expected_image:?}",
                index + 1
            ));
        }
    }

    Ok(VerificationReport {
        coordinate_term_counts: std::array::from_fn(|index| {
            certificate.coordinate_images[index].term_count()
        }),
        inverse_term_counts: std::array::from_fn(|row| {
            std::array::from_fn(|column| certificate.inverse_jacobian[row][column].term_count())
        }),
        collision_image: expected_image,
    })
}

fn main() -> ExitCode {
    match verify() {
        Ok(report) => {
            println!("PASS: det(J_F) = -2");
            println!("PASS: J_F * J_F^-1 = J_F^-1 * J_F = I_3");
            println!("PASS: [D_i, f_j] = delta_ij for all i,j");
            println!("PASS: [D_i, D_j] = 0 for all i,j");
            println!(
                "PASS: three distinct rational points map to ({},{},{})",
                report.collision_image[0], report.collision_image[1], report.collision_image[2]
            );
            println!(
                "term counts: F = {:?}; J^-1 rows = {:?}",
                report.coordinate_term_counts, report.inverse_term_counts
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("FAIL: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rational_arithmetic_is_normalized_and_exact() {
        assert_eq!(Rational::new(-2, -4), Rational::new(1, 2));
        assert_eq!(
            Rational::new(5, 6).plus(Rational::new(7, 15)),
            Rational::new(13, 10)
        );
        assert_eq!(
            Rational::new(14, 15).times(Rational::new(25, 21)),
            Rational::new(10, 9)
        );
        assert_eq!(
            Rational::new(5, 8).plus(Rational::new(7, 12).negated()),
            Rational::new(1, 24)
        );
    }

    #[test]
    fn sparse_polynomial_differentiation_and_evaluation_are_exact() {
        let x = Polynomial::variable(0);
        let y = Polynomial::variable(1);
        let polynomial = x.pow(3).times(&y).plus(&x.scaled(Rational::new(1, 2)));
        let derivative = polynomial.differentiate(0);
        let point = [Rational::integer(2), Rational::integer(3), Rational::ZERO];
        assert_eq!(derivative.evaluate(&point), Rational::new(73, 2));
    }

    #[test]
    fn determinant_is_exactly_minus_two() {
        let coordinate_images = candidate_polynomials();
        let determinant = determinant_3(&jacobian(&coordinate_images));
        assert!(determinant.is_constant(Rational::integer(-2)));
    }

    #[test]
    fn adjugate_is_a_two_sided_inverse() {
        let certificate = compute_certificate().expect("candidate should compute");
        let identity = identity_matrix();
        assert_eq!(
            matrix_product(&certificate.jacobian, &certificate.inverse_jacobian),
            identity
        );
        assert_eq!(
            matrix_product(&certificate.inverse_jacobian, &certificate.jacobian),
            identity
        );
    }

    #[test]
    fn mixed_weyl_commutators_are_kronecker_delta() {
        let certificate = compute_certificate().expect("candidate should compute");
        let commutators: Matrix = std::array::from_fn(|row| {
            std::array::from_fn(|column| {
                apply_vector_field(
                    &certificate.derivative_images[row],
                    &certificate.coordinate_images[column],
                )
            })
        });
        assert_eq!(commutators, identity_matrix());
    }

    #[test]
    fn derivative_images_commute_pairwise() {
        let certificate = compute_certificate().expect("candidate should compute");
        let zero_field: VectorField = std::array::from_fn(|_| Polynomial::zero());
        for left in 0..N_VARS {
            for right in (left + 1)..N_VARS {
                assert_eq!(
                    vector_field_commutator(
                        &certificate.derivative_images[left],
                        &certificate.derivative_images[right],
                    ),
                    zero_field
                );
            }
        }
    }

    #[test]
    fn three_distinct_rational_points_have_the_same_image() {
        let coordinate_images = candidate_polynomials();
        let points = [
            [Rational::ZERO, Rational::ZERO, Rational::new(-1, 4)],
            [Rational::ONE, Rational::new(-3, 2), Rational::new(13, 2)],
            [
                Rational::integer(-1),
                Rational::new(3, 2),
                Rational::new(13, 2),
            ],
        ];
        assert_ne!(points[0], points[1]);
        assert_ne!(points[0], points[2]);
        assert_ne!(points[1], points[2]);
        let expected = [Rational::new(-1, 4), Rational::ZERO, Rational::ZERO];
        for point in &points {
            let image = std::array::from_fn(|index| coordinate_images[index].evaluate(point));
            assert_eq!(image, expected);
        }
    }

    #[test]
    fn full_verification_passes() {
        let report = verify().expect("all exact checks should pass");
        assert_eq!(report.coordinate_term_counts, [7, 6, 3]);
        assert_eq!(
            report.inverse_term_counts,
            [[5, 7, 11], [5, 6, 9], [9, 11, 14]]
        );
    }
}
