/-
Section 4: Theorem 5 (twin contraction and orbit lifting), Corollary 6 (exact orbit
counts) and Corollary 7 (refinement and bounds from partial symmetry information).
-/
import TwinLean.Quotient

open Equiv

set_option linter.unusedSectionVars false

namespace TwinLean

/-! ### Orbits of a group of permutations -/

section Orbit

variable {α β : Type*}

/-- `L x = {ℓ(x) : ℓ ∈ L}` for a group `L ≤ Perm α` acting on `β` through `act`. -/
def orb (L : Subgroup (Perm α)) (act : Perm α → β → β) (x : β) : Set β :=
  {y | ∃ g ∈ L, act g x = y}

/-- `𝒪_L(X) = {L x : x ∈ X}`. -/
def orbs (L : Subgroup (Perm α)) (act : Perm α → β → β) (X : Set β) : Set (Set β) :=
  orb L act '' X

/-- The action on vertices. -/
def vact : Perm α → α → α := fun g x => g x

/-- The induced action on unordered pairs, `ℓ{u, v} = {ℓ(u), ℓ(v)}`. -/
def eact : Perm α → Sym2 α → Sym2 α := fun g e => Sym2.map g e

/-- The two action laws. -/
structure IsAct (act : Perm α → β → β) : Prop where
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)

theorem isAct_vact : IsAct (vact (α := α)) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩

theorem isAct_eact : IsAct (eact (α := α)) :=
  ⟨fun x => by induction x using Sym2.ind; rfl, fun _ _ x => by induction x using Sym2.ind; rfl⟩

@[simp] theorem eact_mk (g : Perm α) (a b : α) : eact g s(a, b) = s(g a, g b) := rfl

variable {L L' : Subgroup (Perm α)} {act : Perm α → β → β}

theorem mem_orb_self (hact : IsAct act) (x : β) : x ∈ orb L act x := ⟨1, one_mem L, hact.one x⟩

theorem orb_mono (hL : L ≤ L') (x : β) : orb L act x ⊆ orb L' act x := by
  rintro y ⟨g, hg, rfl⟩
  exact ⟨g, hL hg, rfl⟩

theorem orb_eq_of_mem (hact : IsAct act) {x y : β} (h : y ∈ orb L act x) :
    orb L act y = orb L act x := by
  obtain ⟨g, hg, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, mul_mem hk hg, hact.mul _ _ _⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k * g⁻¹, mul_mem hk (inv_mem hg), ?_⟩
    rw [hact.mul, ← hact.mul g⁻¹, inv_mul_cancel, hact.one]

/-- A finer group gives at least as many orbits: the reverse bound (10). -/
theorem orbs_ncard_le [Finite β] (hact : IsAct act) (hL : L ≤ L') (S : Set β) :
    (orbs L' act S).ncard ≤ (orbs L act S).ncard := by
  classical
  let f : Set β → Set β := fun B =>
    if h : ∃ x ∈ S, orb L' act x = B then orb L act h.choose else ∅
  have hf : ∀ B ∈ orbs L' act S, ∃ x ∈ S, orb L' act x = B ∧ f B = orb L act x := by
    intro B hB
    have h : ∃ x ∈ S, orb L' act x = B := hB
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [f, dif_pos h]⟩
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_
  · intro B hB
    obtain ⟨x, hx, -, hfx⟩ := hf B hB
    exact ⟨x, hx, hfx.symm⟩
  · intro B₁ h₁ B₂ h₂ he
    obtain ⟨x₁, -, rfl, hf₁⟩ := hf B₁ h₁
    obtain ⟨x₂, -, rfl, hf₂⟩ := hf B₂ h₂
    have he' : orb L act x₁ = orb L act x₂ := by rw [← hf₁, ← hf₂]; exact he
    have hx : x₁ ∈ orb L' act x₂ := orb_mono hL _ (he' ▸ mem_orb_self hact x₁)
    exact orb_eq_of_mem hact hx

end Orbit

/-! ### The groups `Γ_H` -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `Γ_H = ρ⁻¹(H) ≤ Aut(G)`, as a subgroup of `Perm V`. -/
def Gamma (H : Subgroup (Perm (TC G))) : Subgroup (Perm V) :=
  (H.comap ((A G).subtype.comp (rho G))).map (Aut G).subtype

/-- `f` covers `σ` when it maps every class `C` into `σ(C)`. -/
def Covers (f : Perm V) (σ : Perm (TC G)) : Prop := ∀ w, cls G (f w) = σ (cls G w)

variable {H : Subgroup (Perm (TC G))}

theorem mem_Gamma {g : Perm V} :
    g ∈ Gamma G H ↔ ∃ hg : g ∈ Aut G, clsPerm G ⟨g, hg⟩ ∈ H := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

theorem Gamma_le_Aut : Gamma G H ≤ Aut G := fun _ hg => (mem_Gamma.1 hg).1

theorem covers_of_mem_Gamma {g : Perm V} (hg : g ∈ Gamma G H) : ∃ σ ∈ H, Covers g σ := by
  obtain ⟨hA, h⟩ := mem_Gamma.1 hg
  exact ⟨_, h, fun w => rfl⟩

theorem mem_Gamma_of_covers (hH : H ≤ A G) {σ : Perm (TC G)} (hσ : σ ∈ H) {g : Perm V}
    (hc : Covers g σ) : g ∈ Gamma G H := by
  have hA : g ∈ Aut G := mem_Aut_of_covers (hH hσ) hc
  refine mem_Gamma.2 ⟨hA, ?_⟩
  have : clsPerm G ⟨g, hA⟩ = σ := by
    ext C
    induction C using Quotient.inductionOn with | h w => exact hc w
  rwa [this]

theorem exists_cover {σ : Perm (TC G)} (hσ : σ ∈ A G) : ∃ f : Perm V, Covers f σ :=
  ⟨_, cls_assemble σ (someBij hσ)⟩

theorem Covers.mul_K {f k : Perm V} {σ : Perm (TC G)} (hf : Covers f σ) (hk : k ∈ K G) :
    Covers (k * f) σ := fun w => by rw [Perm.mul_apply, hk, hf]

/-- Lifting with one prescribed value. -/
theorem exists_cover_one {σ : Perm (TC G)} (hσ : σ ∈ A G) {u a : V}
    (ha : cls G a = σ (cls G u)) : ∃ f : Perm V, Covers f σ ∧ f u = a := by
  obtain ⟨f, hf⟩ := exists_cover hσ
  have hk : swap (f u) a ∈ K G := swap_mem_K ((hf u).trans ha.symm)
  exact ⟨_, hf.mul_K hk, by simp⟩

/-- Lifting with two prescribed values (the paper uses `Sym(C') × Sym(D') ≤ K` and the
transitivity of `Sym(D)` on `binom(D, 2)`). -/
theorem exists_cover_pair {σ : Perm (TC G)} (hσ : σ ∈ A G) {u v a b : V}
    (huv : u ≠ v) (hab : a ≠ b) (ha : cls G a = σ (cls G u)) (hb : cls G b = σ (cls G v)) :
    ∃ f : Perm V, Covers f σ ∧ f u = a ∧ f v = b := by
  obtain ⟨f, hf⟩ := exists_cover hσ
  obtain ⟨k, hk, hka, hkb⟩ := exists_K_pair (G := G) ((hf u).trans ha.symm)
    ((hf v).trans hb.symm) (fun e => huv (f.injective e)) hab
  exact ⟨k * f, hf.mul_K hk, by simp [hka], by simp [hkb]⟩

/-! ### Theorem 5 -/

variable (G)

/-- Equation (4): `U(O) = ⋃_{C ∈ O} C`. -/
def U (O : Set (TC G)) : Set V := {v | cls G v ∈ O}

/-- Equation (5): `X(F) = ⋃_{{C,D} ∈ F} {{u, v} : u ∈ C, v ∈ D}`, i.e. the unordered pairs
whose pair of classes lies in `F`. -/
def X (F : Set (Sym2 (TC G))) : Set (Sym2 V) := Sym2.map (cls G) ⁻¹' F

/-- Equation (6): `I(O) = ⋃_{C ∈ O} binom(C, 2)`. -/
def I (O : Set (TC G)) : Set (Sym2 V) :=
  {e | ∃ u v, u ≠ v ∧ cls G u = cls G v ∧ cls G u ∈ O ∧ e = s(u, v)}

variable {G}

theorem vorbit_Gamma (hH : H ≤ A G) (v : V) :
    orb (Gamma G H) vact v = U G (orb H vact (cls G v)) := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨σ, hσ, hc⟩ := covers_of_mem_Gamma hg
    exact ⟨σ, hσ, (hc v).symm⟩
  · rintro ⟨σ, hσ, hy⟩
    obtain ⟨f, hf, rfl⟩ := exists_cover_one (hH hσ) hy.symm
    exact ⟨f, mem_Gamma_of_covers hH hσ hf, rfl⟩

/-- Theorem 5, equation (7). -/
theorem eq7 (hH : H ≤ A G) :
    orbs (Gamma G H) vact Set.univ = U G '' orbs H vact Set.univ := by
  ext B
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨_, ⟨cls G v, trivial, rfl⟩, (vorbit_Gamma hH v).symm⟩
  · rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩
    induction C using Quotient.inductionOn with | h v => ?_
    exact ⟨v, trivial, vorbit_Gamma hH v⟩

/-- Edges between distinct twin classes. -/
theorem eorbit_cross (hH : H ≤ A G) {u v : V} (huv : cls G u ≠ cls G v) :
    orb (Gamma G H) eact s(u, v) = X G (orb H eact s(cls G u, cls G v)) := by
  ext e
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨σ, hσ, hc⟩ := covers_of_mem_Gamma hg
    refine ⟨σ, hσ, ?_⟩
    simp [eact, Sym2.map_mk, hc u, hc v]
  · intro he
    induction e using Sym2.ind with | mk a b => ?_
    obtain ⟨σ, hσ, hq⟩ := he
    simp only [eact, Sym2.map_mk, Sym2.eq_iff] at hq
    have hne : ∀ {x y : V}, cls G x = σ (cls G u) → cls G y = σ (cls G v) → x ≠ y := by
      rintro x y hx hy rfl
      exact huv (σ.injective (hx.symm.trans hy))
    rcases hq with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · obtain ⟨f, hf, hfu, hfv⟩ :=
        exists_cover_pair (hH hσ) (cls_ne_of_cls_ne huv) (hne ha.symm hb.symm) ha.symm hb.symm
      exact ⟨f, mem_Gamma_of_covers hH hσ hf, by simp [hfu, hfv]⟩
    · obtain ⟨f, hf, hfu, hfv⟩ :=
        exists_cover_pair (hH hσ) (cls_ne_of_cls_ne huv) (hne hb.symm ha.symm) hb.symm ha.symm
      exact ⟨f, mem_Gamma_of_covers hH hσ hf, by simp [hfu, hfv, Sym2.eq_swap]⟩

/-- Edges internal to a twin class. -/
theorem eorbit_internal (hH : H ≤ A G) {u v : V} (huv : u ≠ v) (h : cls G u = cls G v) :
    orb (Gamma G H) eact s(u, v) = I G (orb H vact (cls G u)) := by
  ext e
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨σ, hσ, hc⟩ := covers_of_mem_Gamma hg
    refine ⟨g u, g v, fun e => huv (g.injective e), by rw [hc, hc, h], ⟨σ, hσ, (hc u).symm⟩, rfl⟩
  · rintro ⟨a, b, hab, hcls, ⟨σ, hσ, hσa⟩, rfl⟩
    obtain ⟨f, hf, hfu, hfv⟩ := exists_cover_pair (hH hσ) huv hab hσa.symm
      (by rw [← hcls, ← h]; exact hσa.symm)
    exact ⟨f, mem_Gamma_of_covers hH hσ hf, by simp [hfu, hfv]⟩

/-- Theorem 5, equation (8). -/
theorem eq8 (hH : H ≤ A G) :
    orbs (Gamma G H) eact G.edgeSet =
      X G '' orbs H eact (Q G).edgeSet ∪ I G '' orbs H vact (Cplus G) := by
  ext B
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with | mk u v => ?_
    rw [SimpleGraph.mem_edgeSet] at he
    by_cases h : cls G u = cls G v
    · right
      refine ⟨_, ⟨cls G u, ?_, rfl⟩, (eorbit_internal hH he.ne h).symm⟩
      exact (tau_eq_one_iff _).2
        ⟨⟨u, rfl⟩, ⟨v, h.symm⟩, fun e => he.ne (congrArg Subtype.val e), he⟩
    · left
      refine ⟨_, ⟨s(cls G u, cls G v), ?_, rfl⟩, (eorbit_cross hH h).symm⟩
      exact (adj_iff_Q_adj h).1 he
  · rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨C, hC, rfl⟩, rfl⟩)
    · induction q using Sym2.ind with | mk C D => ?_
      induction C using Quotient.inductionOn with | h u => ?_
      induction D using Quotient.inductionOn with | h v => ?_
      rw [SimpleGraph.mem_edgeSet] at hq
      have h : cls G u ≠ cls G v := hq.1
      exact ⟨s(u, v), (adj_iff_Q_adj h).2 hq, eorbit_cross hH h⟩
    · obtain ⟨a, b, hab, hadj⟩ := (tau_eq_one_iff C).1 hC
      have hab' : (a : V) ≠ b := fun e => hab (Subtype.ext e)
      refine ⟨s(a, b), hadj, ?_⟩
      rw [eorbit_internal hH hab' (a.2.trans b.2.symm), a.2]

/-- Every block on the right of (7) and (8) is nonempty (each is an orbit). -/
theorem eq7_nonempty (hH : H ≤ A G) : ∀ B ∈ U G '' orbs H vact Set.univ, B.Nonempty := by
  rw [← eq7 hH]
  rintro _ ⟨v, -, rfl⟩
  exact ⟨v, mem_orb_self isAct_vact v⟩

theorem eq8_nonempty (hH : H ≤ A G) :
    ∀ B ∈ X G '' orbs H eact (Q G).edgeSet ∪ I G '' orbs H vact (Cplus G), B.Nonempty := by
  rw [← eq8 hH]
  rintro _ ⟨e, -, rfl⟩
  exact ⟨e, mem_orb_self isAct_eact e⟩

/-- Theorem 5: the two families in (8) are disjoint. No edge orbit contains both an edge
internal to a twin class and an edge between distinct twin classes. -/
theorem eq8_disjoint (hH : H ≤ A G) :
    ∀ F ∈ orbs H eact (Q G).edgeSet, ∀ O ∈ orbs H vact (Cplus G), Disjoint (X G F) (I G O) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨C, -, rfl⟩
  rw [Set.disjoint_left]
  rintro e ⟨σ, hσ, hqe⟩ ⟨u, v, -, huv, -, rfl⟩
  induction q using Sym2.ind with | mk C D => ?_
  rw [SimpleGraph.mem_edgeSet] at hq
  simp only [eact, Sym2.map_mk, huv, Sym2.eq_iff, and_self, or_self] at hqe
  exact hq.1 (σ.injective (hqe.1.trans hqe.2.symm))

/-- `Γ_A = Aut(G)`: taking `H = A` gives the full automorphism group. -/
theorem Gamma_A : Gamma G (A G) = Aut G := by
  ext g
  refine ⟨fun h => Gamma_le_Aut h, fun h => mem_Gamma.2 ⟨h, clsPerm_mem_A _⟩⟩

/-- Theorem 5 with `H = A`: the vertex and edge orbit partitions of `G`. -/
theorem eq7_full : orbs (Aut G) vact Set.univ = U G '' orbs (A G) vact Set.univ := by
  rw [← Gamma_A]; exact eq7 le_rfl

theorem eq8_full : orbs (Aut G) eact G.edgeSet =
    X G '' orbs (A G) eact (Q G).edgeSet ∪ I G '' orbs (A G) vact (Cplus G) := by
  rw [← Gamma_A]; exact eq8 le_rfl

/-! ### Corollary 6 -/

theorem U_injective : Function.Injective (U G) := by
  intro O O' h
  ext C
  induction C using Quotient.inductionOn with | h v => ?_
  exact Iff.of_eq (congrArg (v ∈ ·) h)

theorem X_injective : Function.Injective (X G) := by
  apply Set.preimage_injective.2
  intro q
  induction q using Sym2.ind with | mk C D => ?_
  induction C using Quotient.inductionOn with | h u => ?_
  induction D using Quotient.inductionOn with | h v => ?_
  exact ⟨s(u, v), rfl⟩

theorem Cplus_invariant {σ : Perm (TC G)} (hσ : σ ∈ A G) {C : TC G} (hC : C ∈ Cplus G) :
    σ C ∈ Cplus G := by
  have := congrArg Prod.snd (hσ.2 C)
  simp only [colour] at this
  show tau G (σ C) = 1
  rw [this]; exact hC

theorem orb_subset_Cplus (hH : H ≤ A G) {C : TC G} (hC : C ∈ Cplus G) :
    orb H vact C ⊆ Cplus G := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact Cplus_invariant (hH hσ) hC

/-- For `O ⊆ 𝒞₊`, `I(O)` determines `O`. -/
theorem I_injOn : Set.InjOn (I G) {O | O ⊆ Cplus G} := by
  have key : ∀ O O' : Set (TC G), O ⊆ Cplus G → I G O ⊆ I G O' → O ⊆ O' := by
    intro O O' hO hI C hC
    obtain ⟨a, b, hab, hadj⟩ := (tau_eq_one_iff C).1 (hO hC)
    have hab' : (a : V) ≠ b := fun e => hab (Subtype.ext e)
    have hmem : s((a : V), b) ∈ I G O := ⟨a, b, hab', a.2.trans b.2.symm, by rw [a.2]; exact hC, rfl⟩
    obtain ⟨u, v, -, huv, hu, he⟩ := hI hmem
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [← a.2]
    · rw [← b.2]; exact hu
  intro O hO O' hO' h
  exact (key O O' hO h.le).antisymm (key O' O hO' h.ge)

/-- Corollary 6: `|𝒪_{Aut G}(V)| = |𝒪_A(𝒞)|`. -/
theorem cor6_vertices :
    (orbs (Aut G) vact Set.univ).ncard = (orbs (A G) vact Set.univ).ncard := by
  rw [eq7_full, Set.ncard_image_of_injective _ U_injective]

/-- Corollary 6: `|𝒪_{Aut G}(E)| = |𝒪_A(E(Q))| + |𝒪_A(𝒞₊)|`. -/
theorem cor6_edges :
    (orbs (Aut G) eact G.edgeSet).ncard =
      (orbs (A G) eact (Q G).edgeSet).ncard + (orbs (A G) vact (Cplus G)).ncard := by
  rw [eq8_full, Set.ncard_union_eq, Set.ncard_image_of_injective _ X_injective,
    Set.InjOn.ncard_image]
  · exact I_injOn.mono (by rintro _ ⟨C, hC, rfl⟩; exact orb_subset_Cplus le_rfl hC)
  · rw [Set.disjoint_left]
    rintro B ⟨F, hF, rfl⟩ ⟨O, hO, hOF⟩
    obtain ⟨e, he⟩ := eq8_nonempty (G := G) le_rfl (X G F) (Or.inl ⟨F, hF, rfl⟩)
    exact Set.disjoint_left.1 (eq8_disjoint le_rfl F hF O hO) he (hOF ▸ he)

/-! ### Corollary 7 -/

/-- Corollary 7, (9) for vertices: `Γ_H x ⊆ Aut(G) x` and `|Γ_H x| ≤ |Aut(G) x|`. -/
theorem cor7_vertex (x : V) :
    orb (Gamma G H) vact x ⊆ orb (Aut G) vact x ∧
      (orb (Gamma G H) vact x).ncard ≤ (orb (Aut G) vact x).ncard :=
  ⟨orb_mono Gamma_le_Aut x, Set.ncard_le_ncard (orb_mono Gamma_le_Aut x)⟩

/-- Corollary 7, (9) for edges. -/
theorem cor7_edge (x : Sym2 V) :
    orb (Gamma G H) eact x ⊆ orb (Aut G) eact x ∧
      (orb (Gamma G H) eact x).ncard ≤ (orb (Aut G) eact x).ncard :=
  ⟨orb_mono Gamma_le_Aut x, Set.ncard_le_ncard (orb_mono Gamma_le_Aut x)⟩

/-- Corollary 7: the partitions (7)–(8) refine the full orbit partitions. -/
theorem cor7_refines {β : Type*} {act : Perm V → β → β} (S : Set β) :
    ∀ B ∈ orbs (Gamma G H) act S, ∃ B' ∈ orbs (Aut G) act S, B ⊆ B' := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, orb_mono Gamma_le_Aut x⟩

/-- Corollary 7, (10) for `S = V`. -/
theorem cor7_count_vertices :
    (orbs (Aut G) vact Set.univ).ncard ≤ (orbs (Gamma G H) vact Set.univ).ncard :=
  orbs_ncard_le isAct_vact Gamma_le_Aut _

/-- Corollary 7, (10) for `S = E`. -/
theorem cor7_count_edges :
    (orbs (Aut G) eact G.edgeSet).ncard ≤ (orbs (Gamma G H) eact G.edgeSet).ncard :=
  orbs_ncard_le isAct_eact Gamma_le_Aut _

end TwinLean
