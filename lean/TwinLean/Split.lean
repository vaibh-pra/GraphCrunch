/-
Corollary 4: the extension `1 → K → Aut(G) → A → 1` splits, and `Aut(G) ≅ K ⋊ A`.
-/
import TwinLean.Quotient

open Equiv

set_option linter.unusedSectionVars false

namespace TwinLean

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- A fixed linear order on each class: `C = {C(1), …, C(|C|)}` (indexed from `0`). -/
noncomputable def ord (C : TC G) : Mem G C ≃ Fin (csize G C) := Fintype.equivFin _

variable (G) in
/-- The position `i` of a vertex `v = C(i)` inside its own class. -/
noncomputable def idx (v : V) : ℕ := (ord G (cls G v) ⟨v, rfl⟩ : ℕ)

theorem idx_of (D : TC G) (w : V) (hw : cls G w = D) :
    ((ord G D ⟨w, hw⟩ : Fin _) : ℕ) = idx G w := by
  subst hw; rfl

/-- A vertex is determined by its class and its position. -/
theorem eq_of_cls_idx {w w' : V} (h : cls G w = cls G w') (hi : idx G w = idx G w') : w = w' := by
  have : ord G (cls G w') ⟨w, h⟩ = ord G (cls G w') ⟨w', rfl⟩ :=
    Fin.ext (by rw [idx_of _ w h, idx_of _ w' rfl]; exact hi)
  exact congrArg Subtype.val ((ord G _).injective this)

theorem csize_eq {σ : Perm (TC G)} (hσ : σ ∈ A G) (C : TC G) : csize G (σ C) = csize G C :=
  congrArg Prod.fst (hσ.2 C)

/-- The bijection `C → σ(C)`, `C(i) ↦ σ(C)(i)`. -/
noncomputable def secBij {σ : Perm (TC G)} (hσ : σ ∈ A G) (C : TC G) : Mem G C ≃ Mem G (σ C) :=
  (ord G C).trans ((finCongr (csize_eq hσ C).symm).trans (ord G (σ C)).symm)

/-- The permutation `s(σ)` of the proof of Corollary 4: `s(σ)(C(i)) = σ(C)(i)`. -/
noncomputable def s₀ {σ : Perm (TC G)} (hσ : σ ∈ A G) : Perm V := assemble σ (secBij hσ)

theorem cls_s₀ {σ : Perm (TC G)} (hσ : σ ∈ A G) (v : V) : cls G (s₀ hσ v) = σ (cls G v) :=
  cls_assemble σ _ v

theorem idx_s₀ {σ : Perm (TC G)} (hσ : σ ∈ A G) (v : V) : idx G (s₀ hσ v) = idx G v := by
  rw [← idx_of (σ (cls G v)) _ (cls_s₀ hσ v)]
  simp [s₀, assemble_apply, secBij, idx]

theorem s₀_eq {σ : Perm (TC G)} (hσ : σ ∈ A G) {v w : V} (h1 : cls G w = σ (cls G v))
    (h2 : idx G w = idx G v) : s₀ hσ v = w :=
  eq_of_cls_idx (by rw [cls_s₀ hσ v, h1]) (by rw [idx_s₀ hσ v, h2])

variable (G) in
/-- The section `s : A → Aut(G)`; it is a homomorphism. -/
noncomputable def sec : A G →* Aut G where
  toFun σ := ⟨s₀ σ.2, assemble_mem_Aut σ.2 _⟩
  map_one' := by
    apply Subtype.ext
    ext v
    exact s₀_eq (one_mem (A G)) rfl rfl
  map_mul' σ τ := by
    apply Subtype.ext
    ext v
    have h1 : cls G (s₀ σ.2 (s₀ τ.2 v)) = ((σ * τ : A G) : Perm (TC G)) (cls G v) := by
      rw [cls_s₀ σ.2, cls_s₀ τ.2]; rfl
    have h2 : idx G (s₀ σ.2 (s₀ τ.2 v)) = idx G v := by
      rw [idx_s₀ σ.2, idx_s₀ τ.2]
    exact s₀_eq (σ * τ).2 h1 h2

/-- `s` is a section of `ρ`: `ρ(s(σ)) = σ`. -/
theorem rho_sec (σ : A G) : rho G (sec G σ) = σ :=
  Subtype.ext (rho_assemble σ.2 _)

/-- `Aut(G)` normalises `K`. -/
theorem conj_mem_K (g : Aut G) {k : Perm V} (hk : k ∈ K G) :
    (g : Perm V) * k * (g : Perm V)⁻¹ ∈ K G := by
  intro v
  have h1 : cls G ((g : Perm V) (k ((g : Perm V)⁻¹ v))) = cls G ((g : Perm V) ((g : Perm V)⁻¹ v)) :=
    (cls_map g.2).2 (hk _)
  simpa using h1

/-- Conjugation by an automorphism, as an automorphism of `K`. -/
def conjK (g : Aut G) : K G ≃* K G where
  toFun k := ⟨(g : Perm V) * k * (g : Perm V)⁻¹, conj_mem_K g k.2⟩
  invFun k := ⟨(g : Perm V)⁻¹ * k * (g : Perm V), by
    simpa using conj_mem_K g⁻¹ k.2⟩
  left_inv k := by ext v; simp
  right_inv k := by ext v; simp
  map_mul' a b := by ext v; simp

variable (G) in
/-- The action of `A` on `K` defining the semidirect product: `σ · k = s(σ) k s(σ)⁻¹`. -/
noncomputable def phi : A G →* MulAut (K G) where
  toFun σ := conjK (sec G σ)
  map_one' := by ext k v; simp [conjK]
  map_mul' σ τ := by ext k v; simp [conjK, mul_assoc]

/-- The action permutes the factors of `K`: in the chosen orderings, the block of `σ · k`
on `D` is the block of `k` on `σ⁻¹(D)`, i.e. `(σ · k)_D = k_{σ⁻¹(D)}`. -/
theorem phi_block (σ : A G) (k : K G) (w : V) :
    cls G (((phi G σ k : K G) : Perm V) w) = cls G w ∧
      idx G (((phi G σ k : K G) : Perm V) w) = idx G ((k : Perm V) ((sec G σ⁻¹ : Perm V) w)) := by
  refine ⟨(phi G σ k).2 w, ?_⟩
  have hinv : ((sec G σ : Perm V))⁻¹ = (sec G σ⁻¹ : Perm V) := by
    rw [map_inv]; rfl
  show idx G (((sec G σ : Perm V) * k * (sec G σ : Perm V)⁻¹) w) = _
  rw [hinv, Perm.mul_apply, Perm.mul_apply]
  exact idx_s₀ σ.2 _

/-- The map `(k, σ) ↦ k s(σ)`. -/
noncomputable def cor4Hom : K G ⋊[phi G] A G →* Aut G :=
  SemidirectProduct.lift (Subgroup.inclusion K_le_Aut) (sec G) (fun σ => by ext k v; rfl)

/-- Corollary 4: `(k, σ) ↦ k s(σ)` is an isomorphism `K ⋊ A ≃* Aut(G)`. -/
noncomputable def cor4 : K G ⋊[phi G] A G ≃* Aut G :=
  MulEquiv.ofBijective cor4Hom
    (by
      constructor
      · rw [injective_iff_map_eq_one]
        rintro ⟨k, σ⟩ h
        simp only [cor4Hom, SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk] at h
        have hρ := congrArg (rho G) h
        rw [map_mul, rho_sec, map_one] at hρ
        have hk : rho G (Subgroup.inclusion K_le_Aut k) = 1 := by
          rw [MonoidHom.mem_ker.symm, rho_ker]
          exact k.2
        rw [hk, one_mul] at hρ
        subst hρ
        rw [map_one, mul_one] at h
        have : k = 1 := by
          ext v
          exact congrArg (fun g : Aut G => (g : Perm V) v) h
        subst this; rfl
      · intro g
        refine ⟨⟨⟨(g * (sec G (rho G g))⁻¹ : Aut G), ?_⟩, rho G g⟩, ?_⟩
        · have : g * (sec G (rho G g))⁻¹ ∈ (rho G).ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, rho_sec, mul_inv_cancel]
          rw [rho_ker] at this
          exact this
        · simp only [cor4Hom, SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk]
          apply Subtype.ext
          simp)

theorem cor4_apply (k : K G) (σ : A G) :
    cor4 (SemidirectProduct.inl k * SemidirectProduct.inr σ) =
      Subgroup.inclusion K_le_Aut k * sec G σ := by
  show cor4Hom (SemidirectProduct.inl k * SemidirectProduct.inr σ) = _
  rw [map_mul, cor4Hom, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]

end TwinLean
