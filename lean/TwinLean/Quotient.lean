/-
Sections 2–3: the coloured twin quotient `(Q, c)`, the group `A = Aut(Q, c)`,
and Lemma 3 (the surjection `ρ : Aut(G) → A` with kernel `K`).
-/
import TwinLean.Twin

open Equiv

set_option linter.unusedSectionVars false

namespace TwinLean

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The twin quotient `Q`: distinct classes `C, D` are adjacent iff `G[C, D]` is complete
bipartite. -/
def Q : SimpleGraph (TC G) where
  Adj C D := C ≠ D ∧ ∀ (u : Mem G C) (v : Mem G D), G.Adj u v
  symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, fun u v => (h' v u).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `|C|`. -/
abbrev csize (C : TC G) : ℕ := Fintype.card (Mem G C)

/-- The internal adjacency type `τ(C)` of equation (2). -/
def tau (C : TC G) : ℕ :=
  if 2 ≤ csize G C ∧ ∀ u v : Mem G C, u ≠ v → G.Adj u v then 1 else 0

/-- The colour `c(C) = (|C|, τ(C))` of equation (2). -/
def colour (C : TC G) : ℕ × ℕ := (csize G C, tau G C)

/-- `𝒞₊ = {C : τ(C) = 1}`. -/
def Cplus : Set (TC G) := {C | tau G C = 1}

/-- `A = Aut(Q, c)`: automorphisms of `Q` that preserve the colour. -/
def A : Subgroup (Perm (TC G)) where
  carrier := {σ | (∀ C D, (Q G).Adj (σ C) (σ D) ↔ (Q G).Adj C D) ∧ ∀ C, colour G (σ C) = colour G C}
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun C D => ?_, fun C => ?_⟩
    · simp only [Perm.mul_apply]; rw [ha.1, hb.1]
    · simp only [Perm.mul_apply]; rw [ha.2, hb.2]
  one_mem' := ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩
  inv_mem' := by
    intro a ha
    refine ⟨fun C D => ?_, fun C => ?_⟩
    · rw [← ha.1 (a⁻¹ C) (a⁻¹ D)]; simp
    · rw [← ha.2 (a⁻¹ C)]; simp

variable {G}

theorem cls_ne_of_cls_ne {u v : V} (h : cls G u ≠ cls G v) : u ≠ v := by
  rintro rfl; exact h rfl

/-- By Lemma 1, `Q` records exactly the adjacencies between distinct twin classes. -/
theorem adj_iff_Q_adj {u v : V} (h : cls G u ≠ cls G v) :
    G.Adj u v ↔ (Q G).Adj (cls G u) (cls G v) := by
  constructor
  · intro huv
    refine ⟨h, ?_⟩
    rcases bipartite_complete_or_empty h with hc | he
    · exact hc
    · exact absurd huv (he ⟨u, rfl⟩ ⟨v, rfl⟩)
  · intro hq
    exact hq.2 ⟨u, rfl⟩ ⟨v, rfl⟩

/-- `τ(C) = 1` iff `C` contains an edge. -/
theorem tau_eq_one_iff (C : TC G) :
    tau G C = 1 ↔ ∃ u v : Mem G C, u ≠ v ∧ G.Adj u v := by
  unfold tau
  constructor
  · intro h
    split_ifs at h with hc
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.1 hc.1
    exact ⟨u, v, huv, hc.2 u v huv⟩
  · rintro ⟨u, v, huv, hadj⟩
    rw [ite_eq_left_iff]
    intro hn
    exfalso
    apply hn
    refine ⟨Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩, ?_⟩
    rcases class_complete_or_empty C with hc | he
    · exact hc
    · exact absurd hadj (he u v)

theorem tau_le_one (C : TC G) : tau G C ≤ 1 := by unfold tau; split_ifs <;> simp

/-- Inside a class, two distinct vertices are adjacent iff the class has type 1. -/
theorem adj_iff_tau {u v : V} (huv : u ≠ v) (h : cls G u = cls G v) :
    G.Adj u v ↔ tau G (cls G u) = 1 := by
  rw [tau_eq_one_iff]
  constructor
  · intro hadj
    exact ⟨⟨u, rfl⟩, ⟨v, h.symm⟩, fun e => huv (congrArg Subtype.val e), hadj⟩
  · rintro ⟨a, b, hab, hadj⟩
    have ha : Twin G a u := cls_eq_iff.1 a.2
    have hb : Twin G b v := cls_eq_iff.1 (b.2.trans h)
    exact (adj_congr ha hb (fun e => hab (Subtype.ext e)) huv).1 hadj

/-- Automorphisms preserve the twin relation. -/
theorem twin_map {g : Perm V} (hg : g ∈ Aut G) {u v : V} :
    Twin G (g u) (g v) ↔ Twin G u v := by
  have key : ∀ g ∈ Aut G, ∀ u v, Twin G u v → Twin G (g u) (g v) := by
    intro g hg u v h
    rw [twin_iff] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    refine Or.inr fun w hu hv => ?_
    have hu' : g⁻¹ w ≠ u := fun e => hu (by rw [← e]; simp)
    have hv' : g⁻¹ w ≠ v := fun e => hv (by rw [← e]; simp)
    have := h _ hu' hv'
    rw [← hg u, ← hg v] at this
    simpa using this
  refine ⟨fun h => ?_, key g hg u v⟩
  simpa using key g⁻¹ (inv_mem hg) _ _ h

theorem cls_map {g : Perm V} (hg : g ∈ Aut G) {u v : V} :
    cls G (g u) = cls G (g v) ↔ cls G u = cls G v := by
  rw [cls_eq_iff, cls_eq_iff, twin_map hg]

variable (G)

/-- The permutation of twin classes induced by an automorphism. -/
def clsPerm (g : Aut G) : Perm (TC G) :=
  Quotient.congr (g : Perm V) (fun a b => (twin_map g.2).symm)

variable {G}

@[simp] theorem clsPerm_cls (g : Aut G) (v : V) : clsPerm G g (cls G v) = cls G ((g : Perm V) v) := rfl

/-- An automorphism maps the class of `u` bijectively onto the class of `g u`. -/
def memEquiv (g : Aut G) (C : TC G) : Mem G C ≃ Mem G (clsPerm G g C) :=
  (g : Perm V).subtypeEquiv (fun v => by
    induction C using Quotient.inductionOn with
    | h u => exact (cls_map g.2).symm)

theorem clsPerm_mem_A (g : Aut G) : clsPerm G g ∈ A G := by
  refine ⟨fun C D => ?_, fun C => ?_⟩
  · induction C using Quotient.inductionOn with | h u => ?_
    induction D using Quotient.inductionOn with | h v => ?_
    show (Q G).Adj (cls G ((g : Perm V) u)) (cls G ((g : Perm V) v)) ↔ (Q G).Adj (cls G u) (cls G v)
    by_cases h : cls G u = cls G v
    · rw [h, (cls_map g.2).2 h]
      simp only [SimpleGraph.irrefl]
    · have h' : cls G ((g : Perm V) u) ≠ cls G ((g : Perm V) v) := fun e => h ((cls_map g.2).1 e)
      rw [← adj_iff_Q_adj h, ← adj_iff_Q_adj h', g.2]
  · unfold colour
    have hsize : csize G (clsPerm G g C) = csize G C :=
      (Fintype.card_congr (memEquiv g C)).symm
    refine Prod.ext hsize ?_
    show tau G _ = tau G C
    have h1 := tau_le_one (G := G) (clsPerm G g C)
    have h2 := tau_le_one (G := G) C
    have : tau G (clsPerm G g C) = 1 ↔ tau G C = 1 := by
      rw [tau_eq_one_iff, tau_eq_one_iff]
      constructor
      · rintro ⟨a, b, hab, hadj⟩
        refine ⟨(memEquiv g C).symm a, (memEquiv g C).symm b, by simpa using hab, ?_⟩
        rw [← g.2]
        simpa [memEquiv] using hadj
      · rintro ⟨a, b, hab, hadj⟩
        refine ⟨memEquiv g C a, memEquiv g C b, by simpa using hab, ?_⟩
        simpa [memEquiv] using (g.2 a b).2 hadj
    omega

variable (G)

/-- The homomorphism `ρ : Aut(G) → A`, `ρ(g)(C) = g(C)`. -/
def rho : Aut G →* A G where
  toFun g := ⟨clsPerm G g, clsPerm_mem_A g⟩
  map_one' := by
    ext C
    induction C using Quotient.inductionOn with | h u => rfl
  map_mul' a b := by
    ext C
    induction C using Quotient.inductionOn with | h u => rfl

variable {G}

@[simp] theorem rho_cls (g : Aut G) (v : V) : (rho G g : Perm (TC G)) (cls G v) = cls G ((g : Perm V) v) :=
  rfl

/-- Lemma 3: `ker ρ = K`. -/
theorem rho_ker : (rho G).ker = (K G).subgroupOf (Aut G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_K]
  constructor
  · intro h v
    have := congrArg (fun σ : A G => (σ : Perm (TC G)) (cls G v)) h
    simpa using this
  · intro h
    ext C
    induction C using Quotient.inductionOn with | h u => exact h u

/-- The paper's assembled map `f = ⋃_C f_C` for a family of bijections
`f_C : C → σ(C)`. -/
noncomputable def assemble (σ : Perm (TC G)) (f : ∀ C, Mem G C ≃ Mem G (σ C)) : Perm V :=
  (sigmaFiberEquiv (cls G)).symm.trans ((Equiv.sigmaCongr σ f).trans (sigmaFiberEquiv (cls G)))

theorem assemble_apply (σ : Perm (TC G)) (f : ∀ C, Mem G C ≃ Mem G (σ C)) (v : V) :
    assemble σ f v = f (cls G v) ⟨v, rfl⟩ := rfl

theorem cls_assemble (σ : Perm (TC G)) (f : ∀ C, Mem G C ≃ Mem G (σ C)) (v : V) :
    cls G (assemble σ f v) = σ (cls G v) := (f (cls G v) ⟨v, rfl⟩).2

/-- Lemma 3, key step: any permutation of `V` that covers some `σ ∈ A` (that is, maps each
class `C` onto `σ(C)`) is an automorphism of `G`. -/
theorem mem_Aut_of_covers {σ : Perm (TC G)} (hσ : σ ∈ A G) {f : Perm V}
    (hf : ∀ v, cls G (f v) = σ (cls G v)) : f ∈ Aut G := by
  intro u v
  by_cases h : cls G u = cls G v
  · by_cases huv : u = v
    · subst huv; simp
    have h' : cls G (f u) = cls G (f v) := by rw [hf, hf, h]
    have hne : f u ≠ f v := fun e => huv (f.injective e)
    rw [adj_iff_tau hne h', adj_iff_tau huv h, hf]
    have := congrArg Prod.snd (hσ.2 (cls G u))
    simp only [colour] at this
    rw [this]
  · have h' : cls G (f u) ≠ cls G (f v) := by
      rw [hf, hf]; exact fun e => h (σ.injective e)
    rw [adj_iff_Q_adj h, adj_iff_Q_adj h', hf, hf, hσ.1]

/-- Lemma 3: for `σ ∈ A`, every choice of bijections `f_C : C → σ(C)` defines an automorphism
`f = ⋃ f_C` of `G` with `ρ(f) = σ`. -/
theorem assemble_mem_Aut {σ : Perm (TC G)} (hσ : σ ∈ A G) (f : ∀ C, Mem G C ≃ Mem G (σ C)) :
    assemble σ f ∈ Aut G :=
  mem_Aut_of_covers hσ (cls_assemble σ f)

theorem rho_assemble {σ : Perm (TC G)} (hσ : σ ∈ A G) (f : ∀ C, Mem G C ≃ Mem G (σ C)) :
    (rho G ⟨assemble σ f, assemble_mem_Aut hσ f⟩ : Perm (TC G)) = σ := by
  ext C
  induction C using Quotient.inductionOn with | h u => exact cls_assemble σ f u

/-- Colour preservation gives `|σ(C)| = |C|`, so bijections `f_C` exist. -/
noncomputable def someBij {σ : Perm (TC G)} (hσ : σ ∈ A G) (C : TC G) :
    Mem G C ≃ Mem G (σ C) :=
  Fintype.equivOfCardEq (congrArg Prod.fst (hσ.2 C)).symm

/-- Lemma 3: `ρ` is surjective. -/
theorem rho_surjective : Function.Surjective (rho G) := by
  rintro ⟨σ, hσ⟩
  refine ⟨⟨assemble σ (someBij hσ), assemble_mem_Aut hσ _⟩, ?_⟩
  apply Subtype.ext
  exact rho_assemble hσ _

/-- Lemma 3 as a short exact sequence `1 → K → Aut(G) → A → 1`:
`ρ` is onto and its kernel is `K`. -/
theorem short_exact :
    Function.Surjective (rho G) ∧ (rho G).ker = (K G).subgroupOf (Aut G) :=
  ⟨rho_surjective, rho_ker⟩

/-- Lifting with a prescribed image: for `σ ∈ A` with `σ(cls u) = cls v`, some automorphism
`f` with `ρ(f) = σ` sends `u` to `v`. -/
theorem exists_lift_apply {σ : Perm (TC G)} (hσ : σ ∈ A G) {u v : V}
    (h : σ (cls G u) = cls G v) :
    ∃ f : Aut G, (rho G f : Perm (TC G)) = σ ∧ (f : Perm V) u = v := by
  obtain ⟨f₀, hcov, hA⟩ : ∃ f₀ : Perm V, (∀ w, cls G (f₀ w) = σ (cls G w)) ∧ f₀ ∈ Aut G :=
    ⟨_, cls_assemble σ (someBij hσ), assemble_mem_Aut hσ _⟩
  have hk : swap (f₀ u) v ∈ K G := swap_mem_K ((hcov u).trans h)
  refine ⟨⟨swap (f₀ u) v * f₀, mul_mem (K_le_Aut hk) hA⟩, ?_, ?_⟩
  · ext C
    induction C using Quotient.inductionOn with | h w => ?_
    show cls G (swap (f₀ u) v (f₀ w)) = σ (cls G w)
    rw [hk, hcov]
  · simp

end TwinLean
