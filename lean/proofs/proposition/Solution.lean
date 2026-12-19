import Mathlib
import Target

open Matrix

private def V0 : Matrix (Fin 5) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, 1, 0;
     0, 0, 1;
     0, 0, 0;
     0, 0, 0]

private def V1 : Matrix (Fin 5) (Fin 2) ℂ :=
  !![Complex.I, -1;
     0, 0;
     Complex.I, 0;
     0, 1;
     -Complex.I, Complex.I]

private def V2 : Matrix (Fin 5) (Fin 2) ℂ :=
  !![Complex.I, 0;
     0, 0;
     Complex.I, 1;
     0, Complex.I;
     -1, -Complex.I]

private def V3 : Matrix (Fin 5) (Fin 2) ℂ :=
  !![1, 0;
     -Complex.I, 0;
     0, Complex.I;
     1, -1;
     0, Complex.I]

private def V4 : Matrix (Fin 5) (Fin 2) ℂ :=
  !![0, -Complex.I;
     -1, -Complex.I;
     Complex.I, Complex.I;
     0, Complex.I;
     -1, 0]

private def W0 : Matrix (Fin 3) (Fin 3) ℂ := 1

private noncomputable def W1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 7 : ℝ) : ℂ) • !![3, 1 - Complex.I; 1 + Complex.I, 3]

private noncomputable def W2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 3 : ℝ) : ℂ) • !![1, 0; 0, 1]

private noncomputable def W3 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 8 : ℝ) : ℂ) • !![3, 1; 1, 3]

private noncomputable def W4 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 10 : ℝ) : ℂ) • !![4, -1 - Complex.I; -1 + Complex.I, 3]

private lemma W0_mul : W0 * (V0ᴴ * V0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W0, V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, Fin.sum_univ_three]

private lemma W1_mul : W1 * (V1ᴴ * V1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W1, V1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, Fin.sum_univ_two] <;>
    (try ring) <;> (ring_nf; simp [Complex.I_sq]; norm_num)

private lemma W2_mul : W2 * (V2ᴴ * V2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W2, V2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, Fin.sum_univ_two] <;>
    (try ring) <;> (ring_nf; simp [Complex.I_sq]; norm_num)

private lemma W3_mul : W3 * (V3ᴴ * V3) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W3, V3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, Fin.sum_univ_two] <;>
    (try ring) <;> (ring_nf; simp [Complex.I_sq]; norm_num)

private lemma W4_mul : W4 * (V4ᴴ * V4) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W4, V4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five, Fin.sum_univ_two] <;>
    (try ring) <;> (ring_nf; simp [Complex.I_sq]; norm_num)

private lemma W0_herm : W0ᴴ = W0 := by simp [W0]
private lemma W1_herm : W1ᴴ = W1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W1, Matrix.conjTranspose_apply] <;> ring
private lemma W2_herm : W2ᴴ = W2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W2, Matrix.conjTranspose_apply]
private lemma W3_herm : W3ᴴ = W3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W3, Matrix.conjTranspose_apply]
private lemma W4_herm : W4ᴴ = W4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [W4, Matrix.conjTranspose_apply] <;> ring

private lemma mul_W0 : (V0ᴴ * V0) * W0 = 1 := by
  have h := congr_arg Matrix.conjTranspose W0_mul
  simpa [Matrix.conjTranspose_mul, W0_herm] using h

private lemma mul_W1 : (V1ᴴ * V1) * W1 = 1 := by
  have h := congr_arg Matrix.conjTranspose W1_mul
  simpa [Matrix.conjTranspose_mul, W1_herm] using h

private lemma mul_W2 : (V2ᴴ * V2) * W2 = 1 := by
  have h := congr_arg Matrix.conjTranspose W2_mul
  simpa [Matrix.conjTranspose_mul, W2_herm] using h

private lemma mul_W3 : (V3ᴴ * V3) * W3 = 1 := by
  have h := congr_arg Matrix.conjTranspose W3_mul
  simpa [Matrix.conjTranspose_mul, W3_herm] using h

private lemma mul_W4 : (V4ᴴ * V4) * W4 = 1 := by
  have h := congr_arg Matrix.conjTranspose W4_mul
  simpa [Matrix.conjTranspose_mul, W4_herm] using h

private def matAList : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 2],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -2, 0, 1, 0, 0, 1, 1, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, -2, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 1, 0, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, -1, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 1, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 0, -1, 0]
]

private def listGet {α : Type} (l : List α) (n : ℕ) (d : α) : α :=
  match l, n with
  | [], _ => d
  | a :: _, 0 => a
  | _ :: t, n + 1 => listGet t n d

private def AMat (i j : Fin 25) : ℤ :=
  (listGet (listGet matAList i.val []) j.val 0)

private def matBList : List (List ℤ) := [
  [4, 0, 0, -10, -2, 0, 0, 4, 0, 0, -12, -6, -2, 2, -8, 0, 0, 18, 10, 0, -2, -16, -12, -8, -2],
  [0, 4, 0, -12, 8, 0, 0, -12, 24, 0, 16, -4, 12, -16, 16, 0, 0, 12, 0, 0, -20, 24, -12, 8, 8],
  [0, 0, 4, -24, 4, 0, 0, 0, 16, 0, -24, -16, -4, -8, 4, 0, 0, 48, 16, 0, -24, -8, -28, -8, -4],
  [0, 0, 0, 0, 2, 4, 0, -2, 4, 0, 10, 2, 4, -2, 4, 0, 0, -4, -2, 0, -2, 6, 2, 4, 2],
  [0, 0, 0, -6, 0, 0, 0, -2, 4, 0, -6, -4, -2, -4, 0, 4, 0, 14, 4, 0, -4, -6, -10, -4, 0],
  [0, 0, 0, -10, -2, 0, 4, 4, -4, 0, -20, -6, -2, 6, -8, 0, 0, 22, 10, 0, -6, -12, -12, -8, -6],
  [0, 0, 0, -2, 2, 0, 0, -4, 0, 0, 8, 2, 6, 2, 0, 0, 4, -10, -2, 0, -6, 8, 4, 4, 2],
  [0, 0, 0, 6, -4, 0, 0, 6, -12, 4, -10, 0, -6, 8, -8, 0, 0, -6, 0, 0, 12, -10, 6, -4, -4],
  [0, 0, 0, -6, 4, 0, 0, -6, 12, 0, 6, -4, 6, -8, 8, 0, 0, 6, 0, 4, -12, 10, -6, 4, 4],
  [0, 0, 0, 7, 1, 0, 0, -4, -2, 0, 18, 5, 7, -1, 0, 0, 0, -21, -5, 0, 3, 8, 14, 6, 7],
  [0, 0, 0, 4, -2, 0, 0, 2, -4, 0, -2, -2, -4, 2, -4, 0, 0, 0, 2, 0, 6, -10, 2, -4, -2],
  [0, 0, 0, 5, -1, 0, 0, 0, -2, 0, 6, 3, 1, 1, 0, 0, 0, -7, -3, 0, 5, 0, 6, 2, 1],
  [0, 0, 0, -1, 1, 0, 0, 0, 2, 0, -2, 1, -1, -1, 4, 0, 0, 3, -1, 0, -1, 4, -2, 2, -1],
  [0, 0, 0, -3, 3, 0, 0, -4, 10, 0, 2, -1, 1, -7, 8, 0, 0, 5, -3, 0, -7, 12, -6, 2, 1],
  [0, 0, 0, 2, 2, 0, 0, -4, 4, 0, 12, 6, 6, -2, 4, 0, 0, -10, -6, 0, -2, 12, 4, 8, 2],
  [0, 0, 0, 1, -3, 0, 0, 6, -6, 0, -12, -3, -7, 3, -4, 0, 0, 9, 3, 0, 7, -14, -4, -6, -5],
  [0, 0, 0, -5, 3, 0, 0, -2, 6, 0, 0, -1, 3, -3, 4, 0, 0, 7, 1, 0, -7, 6, -4, 2, 1],
  [0, 0, 0, 6, -2, 0, 0, 4, -8, 0, 0, 2, -2, 6, -4, 0, 0, -10, -2, 0, 6, -4, 8, 0, -2],
  [0, 0, 0, 6, -6, 0, 0, 12, -16, 0, -20, -6, -14, 10, -12, 0, 0, 6, 6, 0, 18, -28, 0, -12, -6],
  [0, 0, 0, 6, -4, 0, 0, 6, -12, 0, -6, 0, -6, 8, -8, 0, 0, -6, 0, 0, 12, -14, 6, -4, -4],
  [0, 0, 0, 0, 2, 0, 0, -2, 4, 0, 6, 2, 4, -2, 4, 0, 0, -4, -2, 0, -2, 6, 2, 4, 2],
  [0, 0, 0, 4, -2, 0, 0, 2, -8, 0, 2, 6, 0, 6, -4, 0, 0, -8, -2, 0, 6, -6, 6, 0, -2],
  [0, 0, 0, -2, 0, 0, 0, -2, 0, 0, -2, 0, 2, 0, 0, 0, 0, 2, 0, 0, -4, 2, -2, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, -2, 4, 0, 6, 2, 4, -2, 4, 0, 0, -4, -2, 0, -2, 10, 2, 4, 2],
  [0, 0, 0, 2, -2, 0, 0, 4, -4, 0, -8, -2, -6, 2, -4, 0, 0, 2, 2, 0, 6, -8, 0, -4, -2]
]

private def BMat (i j : Fin 25) : ℤ :=
  (listGet (listGet matBList i.val []) j.val 0)

private lemma B_mul_A :
    ∀ i j : Fin 25, (∑ k : Fin 25, BMat i k * AMat k j) = if i = j then 4 else 0 := by
  decide

private lemma A_mat_inj (x : Fin 25 → ℝ)
    (hx : ∀ i : Fin 25, (∑ j : Fin 25, (AMat i j : ℝ) * x j) = 0) :
    ∀ k : Fin 25, x k = 0 := by
  intro k
  have h1 : (∑ i : Fin 25, (BMat k i : ℝ) * (∑ j : Fin 25, (AMat i j : ℝ) * x j)) = 0 := by
    simp [hx]
  have h2 : (∑ i : Fin 25, (BMat k i : ℝ) * (∑ j : Fin 25, (AMat i j : ℝ) * x j)) =
      ∑ j : Fin 25, (∑ i : Fin 25, ((BMat k i * AMat i j : ℤ) : ℝ)) * x j := by
    simp_rw [Finset.mul_sum, ← mul_assoc, Int.cast_mul]
    rw [Finset.sum_comm]
    congr 1; ext j
    rw [Finset.sum_mul]
  rw [h2] at h1
  have h3 : ∀ j : Fin 25, (∑ i : Fin 25, ((BMat k i * AMat i j : ℤ) : ℝ)) = if k = j then 4 else 0 := by
    intro j
    have hZ := B_mul_A k j
    have hR : ((∑ i : Fin 25, BMat k i * AMat i j : ℤ) : ℝ) = ((if k = j then (4 : ℤ) else 0) : ℝ) := by
      exact_mod_cast hZ
    simpa [Int.cast_sum] using hR
  simp_rw [h3, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  linarith

private lemma psd_VVH {r : ℕ} (V : Matrix (Fin 5) (Fin r) ℂ) : letI := Complex.partialOrder; (V * Vᴴ).PosSemidef := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  simpa [Matrix.mul_one] using (Matrix.PosSemidef.one (n := Fin r) (R := ℂ)).mul_mul_conjTranspose_same V

private def Smat : Matrix (Fin 5) (Fin 5) ℂ :=
  V0 * V0ᴴ + V1 * V1ᴴ + V2 * V2ᴴ + V3 * V3ᴴ + V4 * V4ᴴ

private lemma Smat_posSemidef : letI := Complex.partialOrder; Smat.PosSemidef := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  unfold Smat
  exact ((((psd_VVH V0).add (psd_VVH V1)).add (psd_VVH V2)).add (psd_VVH V3)).add (psd_VVH V4)

private lemma finsupp_quad (M : Matrix (Fin 5) (Fin 5) ℂ) (x : Fin 5 →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : Fin 5 → ℂ) ⬝ᵥ M.mulVec (x : Fin 5 → ℂ) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.sum_fintype _ _ (by simp)]

private lemma mul_conjTranspose_self_quad {r : ℕ} (V : Matrix (Fin 5) (Fin r) ℂ) (v : Fin 5 → ℂ) :
    star v ⬝ᵥ (V * Vᴴ).mulVec v = ∑ k : Fin r, (Complex.normSq ((Vᴴ.mulVec v) k) : ℂ) := by
  have h1 : star v ⬝ᵥ (V * Vᴴ).mulVec v = star (Vᴴ.mulVec v) ⬝ᵥ (Vᴴ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext k
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, Complex.mul_conj]

private lemma Smat_posDef : letI := Complex.partialOrder; Smat.PosDef := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  refine ⟨Smat_posSemidef.1, ?_⟩
  intro x hx
  rw [finsupp_quad]
  have hsum : star (x : Fin 5 → ℂ) ⬝ᵥ Smat.mulVec (x : Fin 5 → ℂ) =
      (∑ k : Fin 3, (Complex.normSq ((V0ᴴ.mulVec x) k) : ℂ)) +
      (∑ k : Fin 2, (Complex.normSq ((V1ᴴ.mulVec x) k) : ℂ)) +
      (∑ k : Fin 2, (Complex.normSq ((V2ᴴ.mulVec x) k) : ℂ)) +
      (∑ k : Fin 2, (Complex.normSq ((V3ᴴ.mulVec x) k) : ℂ)) +
      (∑ k : Fin 2, (Complex.normSq ((V4ᴴ.mulVec x) k) : ℂ)) := by
    simp only [Smat, Matrix.add_mulVec, dotProduct_add, mul_conjTranspose_self_quad]
  rw [hsum]
  have hre_nonneg : ∀ (r : ℕ) (V : Matrix (Fin 5) (Fin r) ℂ),
      0 ≤ ∑ k : Fin r, Complex.normSq ((Vᴴ.mulVec x) k) := by
    intro r V
    exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hne : ∃ i : Fin 5, x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (Finsupp.ext hall)
  have hpos : 0 < (∑ k : Fin 3, Complex.normSq ((V0ᴴ.mulVec x) k)) +
      (∑ k : Fin 2, Complex.normSq ((V1ᴴ.mulVec x) k)) := by
    by_contra hle
    have h0 : (∑ k : Fin 3, Complex.normSq ((V0ᴴ.mulVec x) k)) +
        (∑ k : Fin 2, Complex.normSq ((V1ᴴ.mulVec x) k)) = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg (hre_nonneg 3 V0) (hre_nonneg 2 V1))
    have hV0 : ∑ k : Fin 3, Complex.normSq ((V0ᴴ.mulVec x) k) = 0 :=
      le_antisymm (by linarith [hre_nonneg 2 V1]) (hre_nonneg 3 V0)
    have hV1 : ∑ k : Fin 2, Complex.normSq ((V1ᴴ.mulVec x) k) = 0 :=
      le_antisymm (by linarith [hre_nonneg 3 V0]) (hre_nonneg 2 V1)
    have hV0k : ∀ k : Fin 3, (V0ᴴ.mulVec x) k = 0 := fun k =>
      Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hV0 k (Finset.mem_univ k))
    have hV1k : ∀ k : Fin 2, (V1ᴴ.mulVec x) k = 0 := fun k =>
      Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hV1 k (Finset.mem_univ k))
    have hx0 : x 0 = 0 := by simpa [V0, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using hV0k 0
    have hx1 : x 1 = 0 := by simpa [V0, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using hV0k 1
    have hx2 : x 2 = 0 := by simpa [V0, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using hV0k 2
    have hx4 : x 4 = 0 := by
      have h := hV1k 0
      simp [V1, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx0, hx1, hx2] at h
      exact h
    have hx3 : x 3 = 0 := by
      have h := hV1k 1
      simp [V1, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hx0, hx1, hx2, hx4] at h
      exact h
    rcases hne with ⟨i, hi⟩
    fin_cases i <;> contradiction
  rw [Complex.lt_def]
  constructor
  · simp only [Complex.zero_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
    linarith [hre_nonneg 2 V2, hre_nonneg 2 V3, hre_nonneg 2 V4]
  · simp only [Complex.zero_im, Complex.add_im, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero, add_zero]

private lemma rank_VVH_eq {r : ℕ} (V : Matrix (Fin 5) (Fin r) ℂ) (W : Matrix (Fin r) (Fin r) ℂ)
    (hW : W * (Vᴴ * V) = 1) (hVW : (Vᴴ * V) * W = 1) :
    (V * Vᴴ).rank = r := by
  apply le_antisymm
  · have hle : (V * Vᴴ).rank ≤ V.rank := Matrix.rank_mul_le_left V Vᴴ
    exact le_trans hle (Matrix.rank_le_width V)
  · have h1 : (W * Vᴴ) * (V * Vᴴ) * (V * W) = 1 := by
      calc (W * Vᴴ) * (V * Vᴴ) * (V * W)
          = (W * (Vᴴ * V)) * ((Vᴴ * V) * W) := by simp [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hW, hVW]
        _ = 1 := Matrix.one_mul _
    have h2 : (1 : Matrix (Fin r) (Fin r) ℂ).rank ≤ (V * Vᴴ).rank := by
      rw [← h1]
      exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    simpa [Matrix.rank_one] using h2

private lemma rank_conj_unit {R S : Matrix (Fin 5) (Fin 5) ℂ} (hRS : R * S = 1) (hSR : S * R = 1)
    (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (R * X * R).rank = X.rank := by
  apply le_antisymm
  · exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  · have hX : X = S * (R * X * R) * S := by
      calc X = 1 * X * 1 := by simp
        _ = (S * R) * X * (R * S) := by rw [hSR, hRS]
        _ = S * (R * X * R) * S := by simp [Matrix.mul_assoc]
    conv_lhs => rw [hX]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

private lemma psd_quad_zero_imp_mulVec_zero {Q : Matrix (Fin 5) (Fin 5) ℂ} :
    letI := Complex.partialOrder;
    Q.PosSemidef → ∀ (v : Fin 5 → ℂ), star v ⬝ᵥ Q.mulVec v = 0 → Q.mulVec v = 0 := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  intro hQ v hv
  set U : Matrix (Fin 5) (Fin 5) ℂ := (hQ.1.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ)
  set e : Fin 5 → ℝ := hQ.1.eigenvalues
  set D : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal (RCLike.ofReal ∘ e)
  have hspec : Q = U * D * Uᴴ := by
    simpa [U, D, e, Matrix.star_eq_conjTranspose] using hQ.1.spectral_theorem
  set w : Fin 5 → ℂ := Uᴴ.mulVec v
  have hquad : star v ⬝ᵥ Q.mulVec v = ∑ i : Fin 5, ((e i : ℂ) * (Complex.normSq (w i) : ℂ)) := by
    rw [hspec]; simp only [← Matrix.mulVec_mulVec]
    have h1 : star v ⬝ᵥ U.mulVec (D.mulVec w) = star w ⬝ᵥ D.mulVec w := by
      rw [Matrix.dotProduct_mulVec]
      congr 1
      ext k
      simp [w, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, D, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Pi.star_apply, Complex.star_def]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (w i)), Complex.mul_conj]
  rw [hquad] at hv
  have hre : ∑ i : Fin 5, e i * Complex.normSq (w i) = 0 := by
    have h := congr_arg Complex.re hv
    simpa [Complex.re_sum] using h
  have hterm : ∀ i : Fin 5, e i * Complex.normSq (w i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hQ.eigenvalues_nonneg j) (Complex.normSq_nonneg _))).mp hre i (Finset.mem_univ i)
  have hDw : D.mulVec w = 0 := by
    ext i
    simp only [Matrix.mulVec_diagonal, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm i) with he | hw
    · simp [he]
    · simp [Complex.normSq_eq_zero.mp hw]
  rw [hspec]; simp only [← Matrix.mulVec_mulVec]
  change U.mulVec (D.mulVec w) = 0
  rw [hDw, Matrix.mulVec_zero]

private lemma factor_delta {r : ℕ} (V : Matrix (Fin 5) (Fin r) ℂ) (W : Matrix (Fin r) (Fin r) ℂ)
    (hVW : (Vᴴ * V) * W = 1) (hWh : Wᴴ = W)
    {Δ : Matrix (Fin 5) (Fin 5) ℂ} (hΔh : Δᴴ = Δ) :
    letI := Complex.partialOrder;
    (V * Vᴴ + Δ).PosSemidef → (V * Vᴴ - Δ).PosSemidef →
    ∃ H : Matrix (Fin r) (Fin r) ℂ, Hᴴ = H ∧ Δ = V * H * Vᴴ := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  intro hP1 hP2
  set P : Matrix (Fin 5) (Fin 5) ℂ := V * W * Vᴴ
  have hPh : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_mul, hWh, Matrix.mul_assoc]
  have hker : ∀ v : Fin 5 → ℂ, Vᴴ.mulVec v = 0 → Δ.mulVec v = 0 := by
    intro v hv
    have hVV : (V * Vᴴ).mulVec v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hq0 : star v ⬝ᵥ (V * Vᴴ).mulVec v = 0 := by rw [hVV, dotProduct_zero]
    have hq1_le : 0 ≤ star v ⬝ᵥ (V * Vᴴ + Δ).mulVec v := by
      have h := hP1.2 (Finsupp.equivFunOnFinite.symm v)
      rw [finsupp_quad] at h
      simpa using h
    have hq2_le : 0 ≤ star v ⬝ᵥ (V * Vᴴ - Δ).mulVec v := by
      have h := hP2.2 (Finsupp.equivFunOnFinite.symm v)
      rw [finsupp_quad] at h
      simpa using h
    have hq1 : 0 ≤ (star v ⬝ᵥ (V * Vᴴ + Δ).mulVec v).re := (Complex.le_def.mp hq1_le).1
    have hq2 : 0 ≤ (star v ⬝ᵥ (V * Vᴴ - Δ).mulVec v).re := (Complex.le_def.mp hq2_le).1
    have him0 : (star v ⬝ᵥ (V * Vᴴ + Δ).mulVec v).im = 0 := (Complex.le_def.mp hq1_le).2.symm
    rw [Matrix.add_mulVec, dotProduct_add, hq0, zero_add] at hq1
    rw [Matrix.sub_mulVec, dotProduct_sub, hq0, zero_sub, Complex.neg_re] at hq2
    have hre0 : (star v ⬝ᵥ Δ.mulVec v).re = 0 := by linarith
    have hq1_zero : star v ⬝ᵥ (V * Vᴴ + Δ).mulVec v = 0 := by
      apply Complex.ext
      · rw [Matrix.add_mulVec, dotProduct_add, hq0, zero_add]; exact hre0
      · exact him0
    have hQ1v := psd_quad_zero_imp_mulVec_zero hP1 v hq1_zero
    rw [Matrix.add_mulVec, hVV, zero_add] at hQ1v
    exact hQ1v
  have hΔP : Δ * (1 - P) = 0 := by
    ext i j
    have hcol : Vᴴ.mulVec (fun k => (1 - P) k j) = 0 := by
      have hVP : Vᴴ * (1 - P) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        calc Vᴴ - Vᴴ * (V * W * Vᴴ) = Vᴴ - ((Vᴴ * V) * W) * Vᴴ := by simp [Matrix.mul_assoc]
          _ = Vᴴ - (1 : Matrix (Fin r) (Fin r) ℂ) * Vᴴ := by rw [hVW]
          _ = 0 := by rw [Matrix.one_mul, sub_self]
      ext k
      have := congr_fun (congr_fun hVP k) j
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using this
    have h0 := congr_fun (hker _ hcol) i
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using h0
  have hΔeq1 : Δ = Δ * P := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hΔP
    exact sub_eq_zero.mp hΔP
  have hΔeq2 : Δ = P * Δ := by
    have h := congr_arg Matrix.conjTranspose hΔeq1
    simpa [Matrix.conjTranspose_mul, hΔh, hPh] using h
  refine ⟨W * Vᴴ * Δ * V * W, ?_, ?_⟩
  · simp [Matrix.conjTranspose_mul, hWh, hΔh, Matrix.mul_assoc]
  · calc Δ = P * Δ := hΔeq2
      _ = P * (Δ * P) := by conv_lhs => rw [hΔeq1]
      _ = V * (W * Vᴴ * Δ * V * W) * Vᴴ := by simp [P, Matrix.mul_assoc]

private def pack25 (H0 : Matrix (Fin 3) (Fin 3) ℂ)
    (H1 H2 H3 H4 : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 25) : ℝ :=
  match k.val with
  | 0 => (H0 0 0).re  | 1 => (H0 1 1).re  | 2 => (H0 2 2).re
  | 3 => (H0 0 1).re  | 4 => (H0 0 1).im  | 5 => (H0 0 2).re
  | 6 => (H0 0 2).im  | 7 => (H0 1 2).re  | 8 => (H0 1 2).im
  | 9 => (H1 0 0).re  | 10 => (H1 1 1).re | 11 => (H1 0 1).re | 12 => (H1 0 1).im
  | 13 => (H2 0 0).re | 14 => (H2 1 1).re | 15 => (H2 0 1).re | 16 => (H2 0 1).im
  | 17 => (H3 0 0).re | 18 => (H3 1 1).re | 19 => (H3 0 1).re | 20 => (H3 0 1).im
  | 21 => (H4 0 0).re | 22 => (H4 1 1).re | 23 => (H4 0 1).re | _ => (H4 0 1).im

private def mat5Coord (M : Matrix (Fin 5) (Fin 5) ℂ) (k : Fin 25) : ℝ :=
  match k.val with
  | 0 => (M 0 0).re  | 1 => (M 1 1).re  | 2 => (M 2 2).re  | 3 => (M 3 3).re  | 4 => (M 4 4).re
  | 5 => (M 0 1).re  | 6 => (M 0 2).re  | 7 => (M 0 3).re  | 8 => (M 0 4).re  | 9 => (M 1 2).re
  | 10 => (M 1 3).re | 11 => (M 1 4).re | 12 => (M 2 3).re | 13 => (M 2 4).re | 14 => (M 3 4).re
  | 15 => (M 0 1).im | 16 => (M 0 2).im | 17 => (M 0 3).im | 18 => (M 0 4).im | 19 => (M 1 2).im
  | 20 => (M 1 3).im | 21 => (M 1 4).im | 22 => (M 2 3).im | 23 => (M 2 4).im | _ => (M 3 4).im

private def mkHerm3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(x0 : ℂ), (x3 : ℂ) + (x4 : ℂ) * Complex.I, (x5 : ℂ) + (x6 : ℂ) * Complex.I;
     (x3 : ℂ) - (x4 : ℂ) * Complex.I, (x1 : ℂ), (x7 : ℂ) + (x8 : ℂ) * Complex.I;
     (x5 : ℂ) - (x6 : ℂ) * Complex.I, (x7 : ℂ) - (x8 : ℂ) * Complex.I, (x2 : ℂ)]

private def mkHerm2 (x0 x1 x2 x3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x0 : ℂ), (x2 : ℂ) + (x3 : ℂ) * Complex.I;
     (x2 : ℂ) - (x3 : ℂ) * Complex.I, (x1 : ℂ)]

private lemma herm3_eq_mk (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : Hᴴ = H) :
    H = mkHerm3 (H 0 0).re (H 1 1).re (H 2 2).re
      (H 0 1).re (H 0 1).im (H 0 2).re (H 0 2).im (H 1 2).re (H 1 2).im := by
  have hdiag : ∀ k : Fin 3, (H k k).im = 0 := fun k =>
    Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hH k) k)
  have h10 : H 1 0 = star (H 0 1) := (congr_fun (congr_fun hH 1) 0).symm
  have h20 : H 2 0 = star (H 0 2) := (congr_fun (congr_fun hH 2) 0).symm
  have h21 : H 2 1 = star (H 1 2) := (congr_fun (congr_fun hH 2) 1).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mkHerm3, hdiag, h10, h20, h21, Complex.star_def]

private lemma herm2_eq_mk (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : Hᴴ = H) :
    H = mkHerm2 (H 0 0).re (H 1 1).re (H 0 1).re (H 0 1).im := by
  have hdiag : ∀ k : Fin 2, (H k k).im = 0 := fun k =>
    Complex.conj_eq_iff_im.mp (congr_fun (congr_fun hH k) k)
  have h10 : H 1 0 = star (H 0 1) := (congr_fun (congr_fun hH 1) 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mkHerm2, hdiag, h10, Complex.star_def]

private lemma sum_fin25 {M : Type*} [AddCommMonoid M] (f : Fin 25 → M) :
    ∑ k : Fin 25, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
      f 20 + f 21 + f 22 + f 23 + f 24 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

private lemma mat5Coord_eq_AMat_mk_1
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℝ)
    (i : Fin 25) (hi : i.val < 9) :
    mat5Coord
      (V0 * mkHerm3 x0 x1 x2 x3 x4 x5 x6 x7 x8 * V0ᴴ +
       V1 * mkHerm2 x9 x10 x11 x12 * V1ᴴ +
       V2 * mkHerm2 x13 x14 x15 x16 * V2ᴴ +
       V3 * mkHerm2 x17 x18 x19 x20 * V3ᴴ +
       V4 * mkHerm2 x21 x22 x23 x24 * V4ᴴ) i =
      (AMat i 0 : ℝ) * x0 + (AMat i 1 : ℝ) * x1 + (AMat i 2 : ℝ) * x2 + (AMat i 3 : ℝ) * x3 +
      (AMat i 4 : ℝ) * x4 + (AMat i 5 : ℝ) * x5 + (AMat i 6 : ℝ) * x6 + (AMat i 7 : ℝ) * x7 +
      (AMat i 8 : ℝ) * x8 + (AMat i 9 : ℝ) * x9 + (AMat i 10 : ℝ) * x10 + (AMat i 11 : ℝ) * x11 +
      (AMat i 12 : ℝ) * x12 + (AMat i 13 : ℝ) * x13 + (AMat i 14 : ℝ) * x14 + (AMat i 15 : ℝ) * x15 +
      (AMat i 16 : ℝ) * x16 + (AMat i 17 : ℝ) * x17 + (AMat i 18 : ℝ) * x18 + (AMat i 19 : ℝ) * x19 +
      (AMat i 20 : ℝ) * x20 + (AMat i 21 : ℝ) * x21 + (AMat i 22 : ℝ) * x22 + (AMat i 23 : ℝ) * x23 +
      (AMat i 24 : ℝ) * x24 := by
  fin_cases i <;> first | omega | (
    simp only [mat5Coord, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, V0, V1, V2, V3, V4, mkHerm3, mkHerm2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_neg, map_one, map_zero];
    dsimp only [AMat, matAList, listGet];
    norm_num;
    try ring)

private lemma mat5Coord_eq_AMat_mk_2
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℝ)
    (i : Fin 25) (hi1 : 9 ≤ i.val) (hi2 : i.val < 17) :
    mat5Coord
      (V0 * mkHerm3 x0 x1 x2 x3 x4 x5 x6 x7 x8 * V0ᴴ +
       V1 * mkHerm2 x9 x10 x11 x12 * V1ᴴ +
       V2 * mkHerm2 x13 x14 x15 x16 * V2ᴴ +
       V3 * mkHerm2 x17 x18 x19 x20 * V3ᴴ +
       V4 * mkHerm2 x21 x22 x23 x24 * V4ᴴ) i =
      (AMat i 0 : ℝ) * x0 + (AMat i 1 : ℝ) * x1 + (AMat i 2 : ℝ) * x2 + (AMat i 3 : ℝ) * x3 +
      (AMat i 4 : ℝ) * x4 + (AMat i 5 : ℝ) * x5 + (AMat i 6 : ℝ) * x6 + (AMat i 7 : ℝ) * x7 +
      (AMat i 8 : ℝ) * x8 + (AMat i 9 : ℝ) * x9 + (AMat i 10 : ℝ) * x10 + (AMat i 11 : ℝ) * x11 +
      (AMat i 12 : ℝ) * x12 + (AMat i 13 : ℝ) * x13 + (AMat i 14 : ℝ) * x14 + (AMat i 15 : ℝ) * x15 +
      (AMat i 16 : ℝ) * x16 + (AMat i 17 : ℝ) * x17 + (AMat i 18 : ℝ) * x18 + (AMat i 19 : ℝ) * x19 +
      (AMat i 20 : ℝ) * x20 + (AMat i 21 : ℝ) * x21 + (AMat i 22 : ℝ) * x22 + (AMat i 23 : ℝ) * x23 +
      (AMat i 24 : ℝ) * x24 := by
  fin_cases i <;> first | omega | (
    simp only [mat5Coord, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, V0, V1, V2, V3, V4, mkHerm3, mkHerm2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_neg, map_one, map_zero];
    dsimp only [AMat, matAList, listGet];
    norm_num;
    try ring)

private lemma mat5Coord_eq_AMat_mk_3
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℝ)
    (i : Fin 25) (hi : 17 ≤ i.val) :
    mat5Coord
      (V0 * mkHerm3 x0 x1 x2 x3 x4 x5 x6 x7 x8 * V0ᴴ +
       V1 * mkHerm2 x9 x10 x11 x12 * V1ᴴ +
       V2 * mkHerm2 x13 x14 x15 x16 * V2ᴴ +
       V3 * mkHerm2 x17 x18 x19 x20 * V3ᴴ +
       V4 * mkHerm2 x21 x22 x23 x24 * V4ᴴ) i =
      (AMat i 0 : ℝ) * x0 + (AMat i 1 : ℝ) * x1 + (AMat i 2 : ℝ) * x2 + (AMat i 3 : ℝ) * x3 +
      (AMat i 4 : ℝ) * x4 + (AMat i 5 : ℝ) * x5 + (AMat i 6 : ℝ) * x6 + (AMat i 7 : ℝ) * x7 +
      (AMat i 8 : ℝ) * x8 + (AMat i 9 : ℝ) * x9 + (AMat i 10 : ℝ) * x10 + (AMat i 11 : ℝ) * x11 +
      (AMat i 12 : ℝ) * x12 + (AMat i 13 : ℝ) * x13 + (AMat i 14 : ℝ) * x14 + (AMat i 15 : ℝ) * x15 +
      (AMat i 16 : ℝ) * x16 + (AMat i 17 : ℝ) * x17 + (AMat i 18 : ℝ) * x18 + (AMat i 19 : ℝ) * x19 +
      (AMat i 20 : ℝ) * x20 + (AMat i 21 : ℝ) * x21 + (AMat i 22 : ℝ) * x22 + (AMat i 23 : ℝ) * x23 +
      (AMat i 24 : ℝ) * x24 := by
  fin_cases i <;> first | omega | (
    simp only [mat5Coord, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, V0, V1, V2, V3, V4, mkHerm3, mkHerm2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_neg, map_one, map_zero];
    dsimp only [AMat, matAList, listGet];
    norm_num;
    try ring)

private lemma mat5Coord_eq_AMat_mk
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℝ)
    (i : Fin 25) :
    mat5Coord
      (V0 * mkHerm3 x0 x1 x2 x3 x4 x5 x6 x7 x8 * V0ᴴ +
       V1 * mkHerm2 x9 x10 x11 x12 * V1ᴴ +
       V2 * mkHerm2 x13 x14 x15 x16 * V2ᴴ +
       V3 * mkHerm2 x17 x18 x19 x20 * V3ᴴ +
       V4 * mkHerm2 x21 x22 x23 x24 * V4ᴴ) i =
      (AMat i 0 : ℝ) * x0 + (AMat i 1 : ℝ) * x1 + (AMat i 2 : ℝ) * x2 + (AMat i 3 : ℝ) * x3 +
      (AMat i 4 : ℝ) * x4 + (AMat i 5 : ℝ) * x5 + (AMat i 6 : ℝ) * x6 + (AMat i 7 : ℝ) * x7 +
      (AMat i 8 : ℝ) * x8 + (AMat i 9 : ℝ) * x9 + (AMat i 10 : ℝ) * x10 + (AMat i 11 : ℝ) * x11 +
      (AMat i 12 : ℝ) * x12 + (AMat i 13 : ℝ) * x13 + (AMat i 14 : ℝ) * x14 + (AMat i 15 : ℝ) * x15 +
      (AMat i 16 : ℝ) * x16 + (AMat i 17 : ℝ) * x17 + (AMat i 18 : ℝ) * x18 + (AMat i 19 : ℝ) * x19 +
      (AMat i 20 : ℝ) * x20 + (AMat i 21 : ℝ) * x21 + (AMat i 22 : ℝ) * x22 + (AMat i 23 : ℝ) * x23 +
      (AMat i 24 : ℝ) * x24 := by
  by_cases h1 : i.val < 9
  · exact mat5Coord_eq_AMat_mk_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i h1
  · by_cases h2 : i.val < 17
    · exact mat5Coord_eq_AMat_mk_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i (by omega) h2
    · exact mat5Coord_eq_AMat_mk_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i (by omega)

private lemma mat5Coord_eq_AMat
    (H0 : Matrix (Fin 3) (Fin 3) ℂ) (h0 : H0ᴴ = H0)
    (H1 : Matrix (Fin 2) (Fin 2) ℂ) (h1 : H1ᴴ = H1)
    (H2 : Matrix (Fin 2) (Fin 2) ℂ) (h2 : H2ᴴ = H2)
    (H3 : Matrix (Fin 2) (Fin 2) ℂ) (h3 : H3ᴴ = H3)
    (H4 : Matrix (Fin 2) (Fin 2) ℂ) (h4 : H4ᴴ = H4)
    (i : Fin 25) :
    mat5Coord (V0 * H0 * V0ᴴ + V1 * H1 * V1ᴴ + V2 * H2 * V2ᴴ + V3 * H3 * V3ᴴ + V4 * H4 * V4ᴴ) i =
      ∑ j : Fin 25, (AMat i j : ℝ) * pack25 H0 H1 H2 H3 H4 j := by
  rw [sum_fin25]
  conv_lhs =>
    rw [herm3_eq_mk H0 h0, herm2_eq_mk H1 h1, herm2_eq_mk H2 h2, herm2_eq_mk H3 h3, herm2_eq_mk H4 h4]
  rw [mat5Coord_eq_AMat_mk]
  rfl

theorem wishpool_target_solution : wishpool_target_prop := by
  letI := Complex.partialOrder
  letI : IsOrderedAddMonoid ℂ := RCLike.toIsOrderedAddMonoid
  letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hS := Smat_posDef
  set U : Matrix (Fin 5) (Fin 5) ℂ := (hS.1.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℂ)
  set e : Fin 5 → ℝ := hS.1.eigenvalues
  have he_pos : ∀ i : Fin 5, 0 < e i := hS.eigenvalues_pos
  set R : Matrix (Fin 5) (Fin 5) ℂ := U * Matrix.diagonal (fun i => ((1 / Real.sqrt (e i) : ℝ) : ℂ)) * Uᴴ
  set Shalf : Matrix (Fin 5) (Fin 5) ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (e i) : ℝ) : ℂ)) * Uᴴ
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.property
  have hUUt : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.mp hS.1.eigenvectorUnitary.property
  have hRh : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hSh : Shalfᴴ = Shalf := by
    simp only [Shalf, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hRSh : R * Shalf = 1 := by
    calc R * Shalf
        = U * (Matrix.diagonal (fun i => ((1 / Real.sqrt (e i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (e i) : ℝ) : ℂ))) * Uᴴ := by
          simp only [R, Shalf, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (1 : Matrix (Fin 5) (Fin 5) ℂ) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij
            have hne : Real.sqrt (e i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (he_pos i))
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
            exact_mod_cast (one_div_mul_cancel hne)
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hShR : Shalf * R = 1 := by
    calc Shalf * R
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (e i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((1 / Real.sqrt (e i) : ℝ) : ℂ))) * Uᴴ := by
          simp only [R, Shalf, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (1 : Matrix (Fin 5) (Fin 5) ℂ) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij
            have hne : Real.sqrt (e i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (he_pos i))
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
            exact_mod_cast (mul_one_div_cancel hne)
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hRSR : R * Smat * R = 1 := by
    have hspec : Smat = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
      simpa [U, e, Matrix.star_eq_conjTranspose] using hS.1.spectral_theorem
    rw [hspec]
    calc R * (U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ) * R
        = U * (Matrix.diagonal (fun i => ((1 / Real.sqrt (e i) : ℝ) : ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ e) *
            Matrix.diagonal (fun i => ((1 / Real.sqrt (e i) : ℝ) : ℂ))) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (1 : Matrix (Fin 5) (Fin 5) ℂ) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij
            have hsq : Real.sqrt (e i) ^ 2 = e i := Real.sq_sqrt (le_of_lt (he_pos i))
            have hne : Real.sqrt (e i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (he_pos i))
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Function.comp_apply,
              RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
            have hreal : 1 / Real.sqrt (e i) * e i * (1 / Real.sqrt (e i)) = 1 := by
              field_simp [hne]; linarith [hsq]
            exact_mod_cast hreal
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  let M : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ
    | 0 => R * (V0 * V0ᴴ) * R
    | 1 => R * (V1 * V1ᴴ) * R
    | 2 => R * (V2 * V2ᴴ) * R
    | 3 => R * (V3 * V3ᴴ) * R
    | 4 => R * (V4 * V4ᴴ) * R
  refine ⟨5, M, ?_, ?_, ?_⟩
  · constructor
    · intro j
      fin_cases j
      · simpa [M, Matrix.mul_assoc, hRh] using (psd_VVH V0).mul_mul_conjTranspose_same R
      · simpa [M, Matrix.mul_assoc, hRh] using (psd_VVH V1).mul_mul_conjTranspose_same R
      · simpa [M, Matrix.mul_assoc, hRh] using (psd_VVH V2).mul_mul_conjTranspose_same R
      · simpa [M, Matrix.mul_assoc, hRh] using (psd_VVH V3).mul_mul_conjTranspose_same R
      · simpa [M, Matrix.mul_assoc, hRh] using (psd_VVH V4).mul_mul_conjTranspose_same R
    · rw [Fin.sum_univ_five]
      dsimp only [M]
      calc R * (V0 * V0ᴴ) * R + R * (V1 * V1ᴴ) * R + R * (V2 * V2ᴴ) * R +
            R * (V3 * V3ᴴ) * R + R * (V4 * V4ᴴ) * R
          = R * Smat * R := by
            simp only [Smat, Matrix.mul_add, Matrix.add_mul]
        _ = 1 := hRSR
  · intro A B hA hB hmid
    have hAB : ∀ j : Fin 5, B j = (2 : ℂ) • M j - A j := by
      intro j
      have h := hmid j
      calc B j = (2 : ℂ) • ((1 / 2 : ℂ) • (A j + B j)) - A j := by
            ext a b; simp
        _ = (2 : ℂ) • M j - A j := by rw [← h]
    let Δ : Fin 5 → Matrix (Fin 5) (Fin 5) ℂ := fun j => Shalf * (A j - M j) * Shalf
    have hΔh : ∀ j : Fin 5, (Δ j)ᴴ = Δ j := by
      intro j
      have hMjh : (M j)ᴴ = M j := by
        fin_cases j <;> simp [M, Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
      simp [Δ, Matrix.conjTranspose_mul, hSh, (hA.1 j).1.eq, hMjh, Matrix.mul_assoc]
    have hShM : ∀ j : Fin 5, Shalf * M j * Shalf =
        match j with
        | 0 => V0 * V0ᴴ | 1 => V1 * V1ᴴ | 2 => V2 * V2ᴴ | 3 => V3 * V3ᴴ | 4 => V4 * V4ᴴ := by
      intro j
      fin_cases j <;> dsimp only [M]
      · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Shalf R, hShR, Matrix.one_mul, hRSh, Matrix.mul_one]
      · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Shalf R, hShR, Matrix.one_mul, hRSh, Matrix.mul_one]
      · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Shalf R, hShR, Matrix.one_mul, hRSh, Matrix.mul_one]
      · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Shalf R, hShR, Matrix.one_mul, hRSh, Matrix.mul_one]
      · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Shalf R, hShR, Matrix.one_mul, hRSh, Matrix.mul_one]
    have hP1 : ∀ j : Fin 5, (Shalf * M j * Shalf + Δ j).PosSemidef := by
      intro j
      have heq : Shalf * M j * Shalf + Δ j = Shalf * A j * Shalf := by
        simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
      rw [heq]
      simpa [hSh, Matrix.mul_assoc] using (hA.1 j).mul_mul_conjTranspose_same Shalf
    have hP2 : ∀ j : Fin 5, (Shalf * M j * Shalf - Δ j).PosSemidef := by
      intro j
      have heq : Shalf * M j * Shalf - Δ j = Shalf * B j * Shalf := by
        rw [hAB j]
        simp only [Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        ext a b; simp; ring
      rw [heq]
      simpa [hSh, Matrix.mul_assoc] using (hB.1 j).mul_mul_conjTranspose_same Shalf
    have hsumΔ : Δ 0 + Δ 1 + Δ 2 + Δ 3 + Δ 4 = 0 := by
      have h1 : ∑ j : Fin 5, (A j - M j) = 0 := by
        rw [Finset.sum_sub_distrib, hA.2]
        have hMsum : ∑ j : Fin 5, M j = 1 := by
          rw [Fin.sum_univ_five]; dsimp only [M]
          calc R * (V0 * V0ᴴ) * R + R * (V1 * V1ᴴ) * R + R * (V2 * V2ᴴ) * R +
                R * (V3 * V3ᴴ) * R + R * (V4 * V4ᴴ) * R
              = R * Smat * R := by simp only [Smat, Matrix.mul_add, Matrix.add_mul]
            _ = 1 := hRSR
        rw [hMsum, sub_self]
      have h2 : ∑ j : Fin 5, Δ j = Shalf * (∑ j : Fin 5, (A j - M j)) * Shalf := by
        dsimp only [Δ]; rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [h1, Matrix.mul_zero, Matrix.zero_mul] at h2
      simpa [Fin.sum_univ_five] using h2
    rcases factor_delta V0 W0 mul_W0 W0_herm (hΔh 0)
      (by simpa [hShM 0] using hP1 0) (by simpa [hShM 0] using hP2 0) with ⟨H0, hH0h, hΔ0⟩
    rcases factor_delta V1 W1 mul_W1 W1_herm (hΔh 1)
      (by simpa [hShM 1] using hP1 1) (by simpa [hShM 1] using hP2 1) with ⟨H1, hH1h, hΔ1⟩
    rcases factor_delta V2 W2 mul_W2 W2_herm (hΔh 2)
      (by simpa [hShM 2] using hP1 2) (by simpa [hShM 2] using hP2 2) with ⟨H2, hH2h, hΔ2⟩
    rcases factor_delta V3 W3 mul_W3 W3_herm (hΔh 3)
      (by simpa [hShM 3] using hP1 3) (by simpa [hShM 3] using hP2 3) with ⟨H3, hH3h, hΔ3⟩
    rcases factor_delta V4 W4 mul_W4 W4_herm (hΔh 4)
      (by simpa [hShM 4] using hP1 4) (by simpa [hShM 4] using hP2 4) with ⟨H4, hH4h, hΔ4⟩
    have hsumV : V0 * H0 * V0ᴴ + V1 * H1 * V1ᴴ + V2 * H2 * V2ᴴ + V3 * H3 * V3ᴴ + V4 * H4 * V4ᴴ = 0 := by
      rw [← hΔ0, ← hΔ1, ← hΔ2, ← hΔ3, ← hΔ4, hsumΔ]
    have hzero25 : ∀ k : Fin 25, pack25 H0 H1 H2 H3 H4 k = 0 := by
      apply A_mat_inj
      intro i
      rw [← mat5Coord_eq_AMat H0 hH0h H1 hH1h H2 hH2h H3 hH3h H4 hH4h i, hsumV]
      fin_cases i <;> simp [mat5Coord]
    have hH0z : H0 = 0 := by
      rw [herm3_eq_mk H0 hH0h]
      have c0 : (H0 0 0).re = 0 := hzero25 0
      have c1 : (H0 1 1).re = 0 := hzero25 1
      have c2 : (H0 2 2).re = 0 := hzero25 2
      have c3 : (H0 0 1).re = 0 := hzero25 3
      have c4 : (H0 0 1).im = 0 := hzero25 4
      have c5 : (H0 0 2).re = 0 := hzero25 5
      have c6 : (H0 0 2).im = 0 := hzero25 6
      have c7 : (H0 1 2).re = 0 := hzero25 7
      have c8 : (H0 1 2).im = 0 := hzero25 8
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkHerm3, c0, c1, c2, c3, c4, c5, c6, c7, c8]
    have hH1z : H1 = 0 := by
      rw [herm2_eq_mk H1 hH1h]
      have c0 : (H1 0 0).re = 0 := hzero25 9
      have c1 : (H1 1 1).re = 0 := hzero25 10
      have c2 : (H1 0 1).re = 0 := hzero25 11
      have c3 : (H1 0 1).im = 0 := hzero25 12
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkHerm2, c0, c1, c2, c3]
    have hH2z : H2 = 0 := by
      rw [herm2_eq_mk H2 hH2h]
      have c0 : (H2 0 0).re = 0 := hzero25 13
      have c1 : (H2 1 1).re = 0 := hzero25 14
      have c2 : (H2 0 1).re = 0 := hzero25 15
      have c3 : (H2 0 1).im = 0 := hzero25 16
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkHerm2, c0, c1, c2, c3]
    have hH3z : H3 = 0 := by
      rw [herm2_eq_mk H3 hH3h]
      have c0 : (H3 0 0).re = 0 := hzero25 17
      have c1 : (H3 1 1).re = 0 := hzero25 18
      have c2 : (H3 0 1).re = 0 := hzero25 19
      have c3 : (H3 0 1).im = 0 := hzero25 20
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkHerm2, c0, c1, c2, c3]
    have hH4z : H4 = 0 := by
      rw [herm2_eq_mk H4 hH4h]
      have c0 : (H4 0 0).re = 0 := hzero25 21
      have c1 : (H4 1 1).re = 0 := hzero25 22
      have c2 : (H4 0 1).re = 0 := hzero25 23
      have c3 : (H4 0 1).im = 0 := hzero25 24
      ext i j; fin_cases i <;> fin_cases j <;> simp [mkHerm2, c0, c1, c2, c3]
    have hΔz : ∀ j : Fin 5, Δ j = 0 := by
      intro j
      fin_cases j
      · simp [hΔ0, hH0z]
      · simp [hΔ1, hH1z]
      · simp [hΔ2, hH2z]
      · simp [hΔ3, hH3z]
      · simp [hΔ4, hH4z]
    have hAM : A = M := by
      funext j
      have h0 : A j - M j = 0 := by
        calc A j - M j = (R * Shalf) * (A j - M j) * (Shalf * R) := by rw [hRSh, hShR, Matrix.one_mul, Matrix.mul_one]
          _ = R * Δ j * R := by simp [Δ, Matrix.mul_assoc]
          _ = 0 := by rw [hΔz j, Matrix.mul_zero, Matrix.zero_mul]
      exact sub_eq_zero.mp h0
    refine ⟨hAM, ?_⟩
    funext j
    rw [hAB j, hAM]
    ext a b; simp; ring
  · have hr0 : (M 0).rank = 3 := by
      dsimp only [M]; rw [rank_conj_unit hRSh hShR]; exact rank_VVH_eq V0 W0 W0_mul mul_W0
    have hr1 : (M 1).rank = 2 := by
      dsimp only [M]; rw [rank_conj_unit hRSh hShR]; exact rank_VVH_eq V1 W1 W1_mul mul_W1
    have hr2 : (M 2).rank = 2 := by
      dsimp only [M]; rw [rank_conj_unit hRSh hShR]; exact rank_VVH_eq V2 W2 W2_mul mul_W2
    have hr3 : (M 3).rank = 2 := by
      dsimp only [M]; rw [rank_conj_unit hRSh hShR]; exact rank_VVH_eq V3 W3 W3_mul mul_W3
    have hr4 : (M 4).rank = 2 := by
      dsimp only [M]; rw [rank_conj_unit hRSh hShR]; exact rank_VVH_eq V4 W4 W4_mul mul_W4
    have huniv : (Finset.univ : Finset (Fin 5)).val = {0, 1, 2, 3, 4} := by decide
    rw [huniv]
    simp [hr0, hr1, hr2, hr3, hr4]
