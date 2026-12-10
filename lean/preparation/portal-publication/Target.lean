import Mathlib

open Finset Polynomial

noncomputable def HosterStumpChow.rank {P : Type} [PartialOrder P] (x : P) : ℕ :=
  (Order.height x).toNat

def HosterStumpChow.simplicial (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) : Prop :=
  ∀ m : P, IsMax m → Nonempty (Set.Iic m ≃o Finset (Fin n))

noncomputable def HosterStumpChow.alpha (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) (T : Finset ℕ) : ℕ := by
  classical
  let Q := {x : WithTop P // x = ⊥ ∨ x = ⊤ ∨
    WithTop.recTopCoe (n + 1) HosterStumpChow.rank x ∈ T}
  exact ((Finset.univ : Finset Q).powerset.filter
    (fun C : Finset Q => IsMaxChain (· ≤ ·) (C : Set Q))).card

noncomputable def HosterStumpChow.beta (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) (S : Finset ℕ) : ℤ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card *
    (HosterStumpChow.alpha P n T : ℤ)

def HosterStumpChow.isolated (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, i + 1 ∉ S

private instance hosterStumpIsolatedDecidable (S : Finset ℕ) :
    Decidable (HosterStumpChow.isolated S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, i + 1 ∉ S))

noncomputable def HosterStumpChow.H (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (Finset.Icc 2 n).powerset.filter HosterStumpChow.isolated,
    C (HosterStumpChow.beta P n S) * X ^ S.card * (1 + X) ^ (n - 2 * S.card)

noncomputable def HosterStumpChow.betaDual (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) (S : Finset ℕ) : ℤ :=
  HosterStumpChow.beta P n (S.image (fun s => n + 1 - s))

noncomputable def HosterStumpChow.Hdual (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (Finset.Icc 2 n).powerset.filter HosterStumpChow.isolated,
    C (HosterStumpChow.betaDual P n S) * X ^ S.card * (1 + X) ^ (n - 2 * S.card)

noncomputable def HosterStumpChow.Haug (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (Finset.Icc 1 n).powerset.filter HosterStumpChow.isolated,
    C (HosterStumpChow.beta P n S) * X ^ S.card * (1 + X) ^ (n + 1 - 2 * S.card)

noncomputable def HosterStumpChow.HaugDual (P : Type) [Fintype P] [DecidableEq P]
    [PartialOrder P] [OrderBot P] (n : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (Finset.Icc 1 n).powerset.filter HosterStumpChow.isolated,
    C (HosterStumpChow.betaDual P n S) * X ^ S.card * (1 + X) ^ (n + 1 - 2 * S.card)

def HosterStumpChow.realRooted (p : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0

/-- Interlacing for monic polynomials of degrees n and n+1,
    with real zeros listed in decreasing order and repeated by multiplicity. -/
def HosterStumpChow.interlaces (n : ℕ) (f g : Polynomial ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ),
    Antitone a ∧ Antitone b ∧
    f = (∏ i : Fin n, (X - C (a i))) ∧
    g = (∏ i : Fin (n + 1), (X - C (b i))) ∧
    ∀ i : Fin n, b i.castSucc ≥ a i ∧ a i ≥ b i.succ

/-- Hoster and Stump, Conjecture 1.5. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] [PartialOrder P] [OrderBot P] (n : ℕ),
    HosterStumpChow.simplicial P n →
      let h := (HosterStumpChow.H P n).map (Int.castRingHom ℝ)
      let hd := (HosterStumpChow.Hdual P n).map (Int.castRingHom ℝ)
      let ha := (HosterStumpChow.Haug P n).map (Int.castRingHom ℝ)
      let had := (HosterStumpChow.HaugDual P n).map (Int.castRingHom ℝ)
      HosterStumpChow.realRooted h ∧
      HosterStumpChow.realRooted hd ∧
      HosterStumpChow.realRooted ha ∧
      ha = had ∧
      HosterStumpChow.interlaces n h ha ∧
      HosterStumpChow.interlaces n hd ha
