/-
Section 2 of "A short proof of twin-quotient decomposition and orbit lifting":
the twin relation, maximal twin classes, and Lemma 1.
-/
import Mathlib

open Equiv

set_option linter.unusedSectionVars false

namespace TwinLean

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `Aut(G)`, as a subgroup of the permutations of `V`. -/
def Aut : Subgroup (Perm V) where
  carrier := {g | ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v}
  mul_mem' := by
    intro a b ha hb u v
    simp only [Set.mem_ofPred_eq, Perm.mul_apply] at *
    rw [ha, hb]
  one_mem' := by intro u v; simp
  inv_mem' := by
    intro a ha u v
    simp only [Set.mem_ofPred_eq] at *
    rw [← ha (a⁻¹ u) (a⁻¹ v)]
    simp

variable {G} in
theorem mem_Aut {g : Perm V} : g ∈ Aut G ↔ ∀ u v, G.Adj (g u) (g v) ↔ G.Adj u v := Iff.rfl

/-- Equation (1): `u ≡_T v ↔ u = v ∨ N(u) \ {v} = N(v) \ {u}`. -/
def Twin (u v : V) : Prop :=
  u = v ∨ G.neighborSet u \ {v} = G.neighborSet v \ {u}

variable {G}

/-- Pointwise form of the twin relation: same neighbours outside `{u, v}`. -/
theorem twin_iff {u v : V} :
    Twin G u v ↔ u = v ∨ ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := by
  unfold Twin
  refine or_congr Iff.rfl ⟨fun h w hu hv => ?_, fun h => ?_⟩
  · have := congrArg (w ∈ ·) h
    simpa [hu, hv] using this
  · ext w
    simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    by_cases hu : w = u
    · subst hu; simp
    by_cases hv : w = v
    · subst hv; simp
    simp [hu, hv, h w hu hv]

theorem Twin.refl (u : V) : Twin G u u := Or.inl rfl

theorem Twin.symm {u v : V} (h : Twin G u v) : Twin G v u := by
  rw [twin_iff] at *
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr fun w hv hu => (h w hu hv).symm

/-- One-step adjacency transfer along a twin. -/
theorem Twin.adj_left {u u' w : V} (h : Twin G u u') (hw : w ≠ u) (hw' : w ≠ u') :
    G.Adj u w ↔ G.Adj u' w := by
  rw [twin_iff] at h
  rcases h with rfl | h
  · rfl
  · exact h w hw hw'

/-- Adjacency is constant along twins, for distinct endpoints. -/
theorem adj_congr {u u' v v' : V} (hu : Twin G u u') (hv : Twin G v v')
    (huv : u ≠ v) (huv' : u' ≠ v') : G.Adj u v ↔ G.Adj u' v' := by
  by_cases h : v = u'
  · subst h
    by_cases h' : v' = u
    · subst h'; exact G.adj_comm _ _
    · -- `adj u v ↔ adj u v'` (twin `v ~ v'` seen from `u`) and then `adj u v' ↔ adj v v'`
      have h1 : G.Adj v u ↔ G.Adj v' u := hv.adj_left huv (Ne.symm h')
      have h2 : G.Adj u v' ↔ G.Adj v v' := hu.adj_left h' huv'.symm
      rw [G.adj_comm u v, h1, G.adj_comm v' u, h2]
  · have h1 : G.Adj u v ↔ G.Adj u' v := hu.adj_left (Ne.symm huv) h
    have h2 : G.Adj v u' ↔ G.Adj v' u' := hv.adj_left (Ne.symm h) huv'
    rw [h1, G.adj_comm u' v, h2, G.adj_comm v' u']

/-- Lemma 1, first claim of the proof: for distinct `u, v`, they are twins iff the
transposition `(u v)` is an automorphism. -/
theorem twin_iff_swap_mem_Aut {u v : V} (huv : u ≠ v) :
    Twin G u v ↔ swap u v ∈ Aut G := by
  constructor
  · intro h x y
    have hs : ∀ z, Twin G (swap u v z) z := by
      intro z
      rw [swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact h.symm
      · subst h2; exact h
      · exact Twin.refl z
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (adj_congr (hs x) (hs y) (by simpa using hxy) hxy)
  · intro h
    rw [twin_iff]
    refine Or.inr fun w hu hv => ?_
    have := h u w
    rwa [swap_apply_left, swap_apply_of_ne_of_ne hu hv, Iff.comm] at this

theorem Twin.trans {u v w : V} (h1 : Twin G u v) (h2 : Twin G v w) : Twin G u w := by
  by_cases huv : u = v
  · subst huv; exact h2
  by_cases hvw : v = w
  · subst hvw; exact h1
  by_cases huw : u = w
  · subst huw; exact Twin.refl u
  -- the paper's argument: `(u w) = (u v)(v w)(u v)`
  rw [twin_iff_swap_mem_Aut huv] at h1
  rw [twin_iff_swap_mem_Aut hvw] at h2
  rw [twin_iff_swap_mem_Aut huw]
  have : swap u w = swap u v * swap v w * swap u v := by
    ext x
    simp only [Perm.mul_apply, swap_apply_def]
    split_ifs <;> simp_all
  rw [this]
  exact mul_mem (mul_mem h1 h2) h1

theorem twin_equivalence : Equivalence (Twin G) :=
  ⟨Twin.refl, Twin.symm, Twin.trans⟩

variable (G)

instance : DecidableRel (Twin G) := fun u v =>
  decidable_of_iff _ twin_iff.symm

/-- The twin relation as a setoid. -/
def twinSetoid : Setoid V := ⟨Twin G, twin_equivalence⟩

/-- The maximal twin classes, the vertex set `𝒞` of the twin quotient. -/
abbrev TC := Quotient (twinSetoid G)

instance : DecidableRel (twinSetoid G).r := fun u v => inferInstanceAs (Decidable (Twin G u v))

/-- The class of a vertex. -/
abbrev cls (v : V) : TC G := Quotient.mk (twinSetoid G) v

/-- The vertices of a class `C`, as a type. -/
abbrev Mem (C : TC G) := {v : V // cls G v = C}

variable {G}

theorem cls_eq_iff {u v : V} : cls G u = cls G v ↔ Twin G u v := Quotient.eq

variable (G)

/-- The group `K = ∏_C Sym(C)`, realised inside `Perm V` as the permutations that fix
every class setwise. `K_mulEquiv_pi` below identifies it with the product. -/
def K : Subgroup (Perm V) where
  carrier := {k | ∀ v, cls G (k v) = cls G v}
  mul_mem' := by
    intro a b ha hb v
    simp only [Set.mem_ofPred_eq, Perm.mul_apply] at *
    rw [ha, hb]
  one_mem' := by intro v; simp
  inv_mem' := by
    intro a ha v
    simp only [Set.mem_ofPred_eq] at *
    simpa using (ha (a⁻¹ v)).symm

variable {G}

theorem mem_K {k : Perm V} : k ∈ K G ↔ ∀ v, cls G (k v) = cls G v := Iff.rfl

/-- Lemma 1: `K ≤ Aut(G)`. -/
theorem K_le_Aut : K G ≤ Aut G := by
  intro k hk u v
  by_cases huv : u = v
  · subst huv; simp
  · exact adj_congr (cls_eq_iff.1 (hk u)) (cls_eq_iff.1 (hk v)) (by simpa using huv) huv

theorem swap_mem_K {u v : V} (h : cls G u = cls G v) : swap u v ∈ K G := by
  intro z
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

/-- Lemma 1: `K` is the product `∏_{C ∈ 𝒞} Sym(C)` acting independently on the classes. -/
def K_mulEquiv_pi : K G ≃* ((C : TC G) → Perm (Mem G C)) where
  toFun k C := (k : Perm V).subtypePerm (p := fun v => cls G v = C)
    (fun v => by rw [k.2 v])
  invFun f := ⟨(Equiv.sigmaFiberEquiv (cls G)).permCongr (Equiv.sigmaCongrRight f), by
      intro v
      exact (f (cls G v) ⟨v, rfl⟩).2⟩
  left_inv k := by
    ext v
    simp [Equiv.permCongr_def, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  right_inv f := by
    funext C
    ext ⟨v, hv⟩
    subst hv
    simp [Equiv.permCongr_def, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  map_mul' a b := by
    funext C
    ext v
    rfl

/-- Lemma 1: each induced graph `G[C]` is complete or empty. -/
theorem class_complete_or_empty (C : TC G) :
    (∀ u v : Mem G C, u ≠ v → G.Adj u v) ∨ (∀ u v : Mem G C, ¬ G.Adj u v) := by
  by_cases h : ∃ u v : Mem G C, G.Adj u v
  · obtain ⟨a, b, hab⟩ := h
    left
    intro u v huv
    have hu : Twin G a u := cls_eq_iff.1 (a.2.trans u.2.symm)
    have hv : Twin G b v := cls_eq_iff.1 (b.2.trans v.2.symm)
    exact (adj_congr hu hv hab.ne (fun e => huv (Subtype.ext e))).1 hab
  · right
    push Not at h
    exact h

/-- Lemma 1: for distinct classes, `G[C, D]` is complete bipartite or empty. -/
theorem bipartite_complete_or_empty {C D : TC G} (hCD : C ≠ D) :
    (∀ (u : Mem G C) (v : Mem G D), G.Adj u v) ∨
      (∀ (u : Mem G C) (v : Mem G D), ¬ G.Adj u v) := by
  have hne : ∀ (u : Mem G C) (v : Mem G D), (u : V) ≠ v := by
    intro u v h
    exact hCD (u.2.symm.trans (by rw [h]; exact v.2))
  by_cases h : ∃ (u : Mem G C) (v : Mem G D), G.Adj u v
  · obtain ⟨a, b, hab⟩ := h
    left
    intro u v
    have hu : Twin G a u := cls_eq_iff.1 (a.2.trans u.2.symm)
    have hv : Twin G b v := cls_eq_iff.1 (b.2.trans v.2.symm)
    exact (adj_congr hu hv (hne a b) (hne u v)).1 hab
  · right
    push Not at h
    exact h

/-- `K` is doubly transitive inside the classes: ordered pairs of distinct vertices with
matching classes can be moved onto each other by an element of `K`. -/
theorem exists_K_pair {a b a' b' : V} (ha : cls G a = cls G a') (hb : cls G b = cls G b')
    (hab : a ≠ b) (hab' : a' ≠ b') : ∃ k ∈ K G, k a = a' ∧ k b = b' := by
  set b'' := swap a a' b with hb''
  refine ⟨swap b'' b' * swap a a', mul_mem ?_ (swap_mem_K ha), ?_, ?_⟩
  · apply swap_mem_K
    rw [hb'']
    have := (swap_mem_K (G := G) ha) b
    rw [this, hb]
  · have h1 : a' ≠ b'' := by
      rw [hb'']
      intro h
      apply hab
      have := congrArg (swap a a') h
      simpa using this
    simp only [Perm.mul_apply, swap_apply_left]
    exact swap_apply_of_ne_of_ne h1 hab'
  · simp [hb'']

end TwinLean
