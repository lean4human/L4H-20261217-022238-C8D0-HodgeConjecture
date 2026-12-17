import Mathlib

-- Adapted from hodge-computer/statement at f65f5af0876447afc7007b0bb75a8d4bc52c262d.
-- Licensed under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the Lean4Human frozen toolchain with a universal local cone chart witness,
-- analytic ambient extensions, and the rational ordinary Hodge conjecture.

open Set Topology TopologicalSpace

abbrev CP (N : ℕ) := Projectivization ℂ (Fin (N + 1) → ℂ)

instance (N : ℕ) : TopologicalSpace (CP N) :=
  TopologicalSpace.coinduced (Projectivization.mk' (V := Fin (N + 1) → ℂ) ℂ) inferInstance

private theorem hodgeProjectivizationCoinducing (N : ℕ) :
    IsCoinducing (Projectivization.mk' (V := Fin (N + 1) → ℂ) ℂ) :=
  ⟨rfl⟩

def projZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (CP N) :=
  {p | ∀ z : Fin (N + 1) → ℂ, (hz : z ≠ 0) → Projectivization.mk ℂ z hz = p →
    ∀ f ∈ S, MvPolynomial.eval z f = 0}

lemma mem_projZeroLocus_mk_iff {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ m, f.IsHomogeneous m) {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ projZeroLocus S ↔ ∀ f ∈ S, MvPolynomial.eval z f = 0 := by
  constructor
  · intro h
    exact h z hz rfl
  · intro h w hw hmk f hf
    obtain ⟨m, hm⟩ := hS f hf
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ w z hw hz).mp hmk
    have hsmul : w = (c : ℂ) • z := hc.symm
    rw [hsmul, hm.eval_smul (c : ℂ) z, h f hf, mul_zero]

def zariskiClosedSets (N : ℕ) : Set (Set (CP N)) :=
  {Z | ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ S, ∃ m, f.IsHomogeneous m) ∧ Z = projZeroLocus S}

lemma empty_mem_zariskiClosedSets (N : ℕ) : ∅ ∈ zariskiClosedSets N := by
  refine ⟨{(1 : MvPolynomial (Fin (N + 1)) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [mem_singleton_iff.mp hf]
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · ext p
    simp only [mem_empty_iff_false, false_iff]
    intro hp
    have h1 := hp p.rep p.rep_nonzero p.mk_rep 1 (mem_singleton 1)
    simp at h1

lemma univ_mem_zariskiClosedSets (N : ℕ) : Set.univ ∈ zariskiClosedSets N := by
  refine ⟨∅, by simp, ?_⟩
  ext p
  simp [projZeroLocus]

lemma sInter_mem_zariskiClosedSets (N : ℕ) (A : Set (Set (CP N)))
    (hA : A ⊆ zariskiClosedSets N) : ⋂₀ A ∈ zariskiClosedSets N := by
  classical
  let S : ∀ Z : A, Set (MvPolynomial (Fin (N + 1)) ℂ) := fun Z => (hA Z.2).choose
  have hS_hom : ∀ Z : A, ∀ f ∈ S Z, ∃ m, f.IsHomogeneous m := fun Z => (hA Z.2).choose_spec.1
  have hS_eq : ∀ Z : A, (Z : Set (CP N)) = projZeroLocus (S Z) := fun Z => (hA Z.2).choose_spec.2
  refine ⟨⋃ Z : A, S Z, ?_, ?_⟩
  · rintro f hf
    obtain ⟨Z, hZ⟩ := mem_iUnion.mp hf
    exact hS_hom Z f hZ
  · ext p
    simp only [mem_sInter]
    constructor
    · intro hp z hz hmk f hf
      obtain ⟨Z, hZ⟩ := mem_iUnion.mp hf
      have hpZ : p ∈ (Z : Set (CP N)) := hp Z Z.2
      rw [hS_eq Z] at hpZ
      exact hpZ z hz hmk f hZ
    · intro hp Z hZ
      have hZeq : Z = projZeroLocus (S ⟨Z, hZ⟩) := hS_eq ⟨Z, hZ⟩
      rw [hZeq]
      intro z hz hmk f hf
      exact hp z hz hmk f (mem_iUnion.mpr ⟨⟨Z, hZ⟩, hf⟩)

lemma union_mem_zariskiClosedSets (N : ℕ) {Z₁ Z₂ : Set (CP N)}
    (h₁ : Z₁ ∈ zariskiClosedSets N) (h₂ : Z₂ ∈ zariskiClosedSets N) :
    Z₁ ∪ Z₂ ∈ zariskiClosedSets N := by
  obtain ⟨S₁, hS₁_hom, rfl⟩ := h₁
  obtain ⟨S₂, hS₂_hom, rfl⟩ := h₂
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {h | ∃ f ∈ S₁, ∃ g ∈ S₂, h = f * g}
  have hS_hom : ∀ h ∈ S, ∃ m, h.IsHomogeneous m := by
    rintro h ⟨f, hf, g, hg, rfl⟩
    obtain ⟨m₁, hm₁⟩ := hS₁_hom f hf
    obtain ⟨m₂, hm₂⟩ := hS₂_hom g hg
    exact ⟨m₁ + m₂, hm₁.mul hm₂⟩
  refine ⟨S, hS_hom, ?_⟩
  ext p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [mem_union, mem_projZeroLocus_mk_iff hS₁_hom hz, mem_projZeroLocus_mk_iff hS₂_hom hz,
      mem_projZeroLocus_mk_iff hS_hom hz]
    constructor
    · rintro (h | h) _ ⟨f, hf, g, hg, rfl⟩
      · simp [h f hf]
      · simp [h g hg]
    · intro h
      by_cases h1 : ∀ f ∈ S₁, MvPolynomial.eval z f = 0
      · exact Or.inl h1
      · right
        push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        intro g hg
        have hfg : MvPolynomial.eval z (f * g) = 0 := h (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul, mul_eq_zero] at hfg
        exact hfg.resolve_left hfz

@[instance_reducible]
def zariskiTopology (N : ℕ) : TopologicalSpace (CP N) :=
  TopologicalSpace.ofClosed (zariskiClosedSets N)
    (empty_mem_zariskiClosedSets N)
    (sInter_mem_zariskiClosedSets N)
    (fun _ h₁ _ h₂ => union_mem_zariskiClosedSets N h₁ h₂)

lemma isClosed_zariskiTopology_iff {N : ℕ} {Z : Set (CP N)} :
    IsClosed[zariskiTopology N] Z ↔ Z ∈ zariskiClosedSets N := by
  let _ : TopologicalSpace (CP N) := zariskiTopology N
  rw [← isOpen_compl_iff]
  change Zᶜᶜ ∈ zariskiClosedSets N ↔ Z ∈ zariskiClosedSets N
  rw [compl_compl]

theorem isClosed_analytic_of_isClosed_zariski {N : ℕ} {Z : Set (CP N)}
    (hZ : IsClosed[zariskiTopology N] Z) : IsClosed Z := by
  rw [isClosed_zariskiTopology_iff] at hZ
  obtain ⟨S, hS_hom, rfl⟩ := hZ
  rw [← (hodgeProjectivizationCoinducing N).isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' projZeroLocus S =
      ⋂ f ∈ S, {z : {v : Fin (N + 1) → ℂ // v ≠ 0} | MvPolynomial.eval z.1 f = 0} := by
    ext z
    simp only [mem_preimage, Projectivization.mk'_eq_mk, mem_projZeroLocus_mk_iff hS_hom z.2,
      mem_iInter, mem_ofPred_eq]
  rw [hpre]
  refine isClosed_biInter fun f _ => ?_
  have hcont : Continuous (fun z : {v : Fin (N + 1) → ℂ // v ≠ 0} => MvPolynomial.eval z.1 f) :=
    (MvPolynomial.continuous_eval (p := f)).comp continuous_subtype_val
  exact isClosed_singleton.preimage hcont

lemma mvPolynomial_contDiff_eval {N : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) :
    ContDiff ℂ (⊤ : WithTop ℕ∞) (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun v : Fin (N + 1) → ℂ => v i) :=
      contDiff_apply ℂ (fun _ : Fin (N + 1) => ℂ) i
    simpa [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

lemma mvPolynomial_differentiable_eval {N : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) :
    Differentiable ℂ (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v F) :=
  (mvPolynomial_contDiff_eval F).differentiable (by simp)

lemma fderiv_mvPolynomial_eval_smul {N m : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous m) (c : ℂ) (z v : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun w => MvPolynomial.eval w F) (c • z) (c • v) =
      c ^ m * fderiv ℂ (fun w => MvPolynomial.eval w F) z v := by
  let g : (Fin (N + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w F
  have hg : Differentiable ℂ g := mvPolynomial_differentiable_eval F
  let L : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) := c • ContinuousLinearMap.id ℂ _
  have hcomp : (fun w => g (L w)) = fun w => c ^ m * g w := by
    ext w
    exact hF.eval_smul c w
  have h1 : HasFDerivAt (fun w => g (L w)) ((fderiv ℂ g (L z)).comp L) z :=
    (hg (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun w => c ^ m * g w) (c ^ m • fderiv ℂ g z) z :=
    (hg z).hasFDerivAt.const_smul (c ^ m)
  rw [hcomp] at h1
  have heq := h1.unique h2
  have happ := congrArg (fun T : (Fin (N + 1) → ℂ) →L[ℂ] ℂ => T v) heq
  simpa [L, g, smul_eq_mul] using happ

lemma fderiv_mvPolynomial_eval_self {N m : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous m) (z : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun w => MvPolynomial.eval w F) z z = (m : ℂ) * MvPolynomial.eval z F := by
  let g : (Fin (N + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w F
  have hg : Differentiable ℂ g := mvPolynomial_differentiable_eval F
  let γ : ℂ → Fin (N + 1) → ℂ := fun t => t • z
  have hγ : HasDerivAt γ z 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
  have h1 : HasDerivAt (fun t => g (γ t)) (fderiv ℂ g (γ 1) z) 1 :=
    (hg (γ 1)).hasFDerivAt.comp_hasDerivAt 1 hγ
  have hcomp : (fun t => g (γ t)) = fun t => t ^ m * g z := by
    ext t
    exact hF.eval_smul t z
  have h2 : HasDerivAt (fun t : ℂ => t ^ m * g z) ((m : ℂ) * (1 : ℂ) ^ (m - 1) * g z) 1 :=
    (hasDerivAt_pow m (1 : ℂ)).mul_const (g z)
  rw [hcomp] at h1
  have heq := h1.unique h2
  simpa [γ, g] using heq

def puncturedCone {N : ℕ} (S : Set (CP N)) : Set (Fin (N + 1) → ℂ) :=
  {z | ∃ hz : z ≠ 0, Projectivization.mk ℂ z hz ∈ S}

structure SmoothProjectiveVariety (N d : ℕ) where
  dim_le : d ≤ N
  carrier : Set (CP N)
  isClosed_zariski : IsClosed[zariskiTopology N] carrier
  isSmooth : ∀ z : Fin (N + 1) → ℂ, (hz : z ≠ 0) → Projectivization.mk ℂ z hz ∈ carrier →
    ∃ (W : Set (Fin (N + 1) → ℂ)) (F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ),
      IsOpen W ∧ z ∈ W ∧ (∀ w ∈ W, w ≠ 0) ∧
      (∀ j, ∃ m, (F j).IsHomogeneous m) ∧
      (∀ j, ∀ w : Fin (N + 1) → ℂ, (hw : w ≠ 0) →
        Projectivization.mk ℂ w hw ∈ carrier → MvPolynomial.eval w (F j) = 0) ∧
      (∀ w ∈ W, (∃ hw : w ≠ 0, Projectivization.mk ℂ w hw ∈ carrier) ↔
        ∀ j, MvPolynomial.eval w (F j) = 0) ∧
      LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)
  localConeParam {z : Fin (N + 1) → ℂ} (_ : z ∈ puncturedCone carrier)
      {W : Set (Fin (N + 1) → ℂ)} {F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ}
      (_ : IsOpen W) (_ : z ∈ W)
      (_ : ∀ j, ∀ w ∈ puncturedCone carrier, MvPolynomial.eval w (F j) = 0)
      (_ : ∀ w ∈ W, w ∈ puncturedCone carrier ↔ ∀ j, MvPolynomial.eval w (F j) = 0)
      (_ : LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)) :
    let D : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
      ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
    ∃ (γ : D.ker → (Fin (N + 1) → ℂ)) (B : Set D.ker),
      IsOpen B ∧ (0 : D.ker) ∈ B ∧ γ 0 = z ∧ ContDiffOn ℂ (2 : WithTop ℕ∞) γ B ∧
      HasStrictFDerivAt γ D.ker.subtypeL 0 ∧ (∀ y ∈ B, γ y ∈ W ∧ γ y ∈ puncturedCone carrier)

noncomputable def zariskiDim {N : ℕ} (Z : Set (CP N)) : WithBot ℕ∞ :=
  @topologicalKrullDim ↥Z (TopologicalSpace.induced Subtype.val (zariskiTopology N))

noncomputable abbrev SmoothProjectiveVariety.topCat {N d : ℕ} (X : SmoothProjectiveVariety N d) : TopCat.{0} := TopCat.of ↥X.carrier

def SmoothProjectiveVariety.cone {N d : ℕ} (X : SmoothProjectiveVariety N d) : Set (Fin (N + 1) → ℂ) :=
  puncturedCone X.carrier

def SmoothProjectiveVariety.coneOfOpen {N d : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) : Set (Fin (N + 1) → ℂ) :=
  {z | ∃ hz : z ≠ 0, ∃ hx : Projectivization.mk ℂ z hz ∈ X.carrier,
    ⟨Projectivization.mk ℂ z hz, hx⟩ ∈ U}

def SmoothProjectiveVariety.complOpen {N d : ℕ} (X : SmoothProjectiveVariety N d) (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z) : Opens X.topCat :=
  ⟨{x : X.topCat | (x : CP N) ∉ Z},
    (isClosed_analytic_of_isClosed_zariski hZ).isOpen_compl.preimage continuous_subtype_val⟩

lemma SmoothProjectiveVariety.coneOfOpen_subset_cone {N d : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) : X.coneOfOpen U ⊆ X.cone :=
  fun _ ⟨hz, hx, _⟩ => ⟨hz, hx⟩

lemma SmoothProjectiveVariety.coneOfOpen_mono {N d : ℕ} (X : SmoothProjectiveVariety N d) {U V : Opens X.topCat} (h : U ≤ V) : X.coneOfOpen U ⊆ X.coneOfOpen V :=
  fun _ ⟨hz, hx, hU⟩ => ⟨hz, hx, h hU⟩

lemma SmoothProjectiveVariety.smul_mem_coneOfOpen {N d : ℕ} (X : SmoothProjectiveVariety N d) {U : Opens X.topCat} {c : ℂ} (hc : c ≠ 0) {z : Fin (N + 1) → ℂ}
    (hz : z ∈ X.coneOfOpen U) : c • z ∈ X.coneOfOpen U := by
  obtain ⟨hz0, hx, hU⟩ := hz
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz0
  have hmk : Projectivization.mk ℂ (c • z) hcz = Projectivization.mk ℂ z hz0 :=
    (Projectivization.mk_eq_mk_iff ℂ (c • z) z hcz hz0).mpr ⟨Units.mk0 c hc, rfl⟩
  refine ⟨hcz, hmk ▸ hx, ?_⟩
  convert hU using 1
  exact Subtype.ext hmk

lemma SmoothProjectiveVariety.coneOfOpen_iSup {N d : ℕ} (X : SmoothProjectiveVariety N d) {ι : Type*} (U : ι → Opens X.topCat) :
    X.coneOfOpen (iSup U) = ⋃ i, X.coneOfOpen (U i) := by
  ext z
  simp only [SmoothProjectiveVariety.coneOfOpen, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hz, hx, hU⟩
    rw [Opens.mem_iSup] at hU
    obtain ⟨i, hi⟩ := hU
    exact ⟨i, hz, hx, hi⟩
  · rintro ⟨i, hz, hx, hi⟩
    exact ⟨hz, hx, Opens.mem_iSup.mpr ⟨i, hi⟩⟩

lemma SmoothProjectiveVariety.exists_open_nhds_coneOfOpen {N d : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) {z : Fin (N + 1) → ℂ}
    (hz : z ∈ X.coneOfOpen U) :
    ∃ W : Set (Fin (N + 1) → ℂ), IsOpen W ∧ z ∈ W ∧ (∀ w ∈ W, w ≠ 0) ∧
      (∀ w ∈ W, w ∈ X.cone → w ∈ X.coneOfOpen U) := by
  obtain ⟨hz0, hx, hU⟩ := hz
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp U.isOpen
  let W : Set (Fin (N + 1) → ℂ) :=
    {w | ∃ hw : w ≠ 0, Projectivization.mk ℂ w hw ∈ V}
  have hWopen : IsOpen W := by
    have hpre : IsOpen (Projectivization.mk' ℂ ⁻¹' V) :=
      hVopen.preimage (hodgeProjectivizationCoinducing N).continuous
    have hopenSub : IsOpen ({w : Fin (N + 1) → ℂ | w ≠ 0}) := isOpen_ne
    have hW_eq : W = Subtype.val '' (Projectivization.mk' ℂ ⁻¹' V) := by
      ext w
      constructor
      · rintro ⟨hw, hwV⟩
        exact ⟨⟨w, hw⟩, hwV, rfl⟩
      · rintro ⟨⟨w, hw⟩, hwV, rfl⟩
        exact ⟨hw, hwV⟩
    rw [hW_eq]
    exact hopenSub.isOpenMap_subtype_val _ hpre
  refine ⟨W, hWopen, ?_, ?_, ?_⟩
  · refine ⟨hz0, ?_⟩
    have : (⟨Projectivization.mk ℂ z hz0, hx⟩ : X.carrier) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]; exact hU
    exact this
  · intro w hw; exact hw.1
  · rintro w ⟨hw0, hwV⟩ ⟨_, hwx⟩
    refine ⟨hw0, hwx, ?_⟩
    have : (⟨Projectivization.mk ℂ w hw0, hwx⟩ : X.carrier) ∈ Subtype.val ⁻¹' V := hwV
    rwa [hVeq] at this

open Filter Metric CategoryTheory CategoryTheory.Limits Opposite
open scoped Real ZeroObject

noncomputable def SmoothProjectiveVariety.coneTangentSpace {N d : ℕ} (X : SmoothProjectiveVariety N d) (z : Fin (N + 1) → ℂ) :
    Submodule ℂ (Fin (N + 1) → ℂ) :=
  ⨅ (F : MvPolynomial (Fin (N + 1)) ℂ) (_ : ∃ m, F.IsHomogeneous m)
    (_ : ∀ w ∈ X.cone, MvPolynomial.eval w F = 0),
    LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v F) z).toLinearMap

lemma SmoothProjectiveVariety.mem_coneTangentSpace_iff {N d : ℕ} (X : SmoothProjectiveVariety N d) {z v : Fin (N + 1) → ℂ} :
    v ∈ X.coneTangentSpace z ↔
      ∀ (F : MvPolynomial (Fin (N + 1)) ℂ), (∃ m, F.IsHomogeneous m) →
        (∀ w ∈ X.cone, MvPolynomial.eval w F = 0) →
        fderiv ℂ (fun w => MvPolynomial.eval w F) z v = 0 := by
  simp [SmoothProjectiveVariety.coneTangentSpace]

theorem SmoothProjectiveVariety.mem_coneTangentSpace_self {N d : ℕ} (X : SmoothProjectiveVariety N d) (z : Fin (N + 1) → ℂ) (hz : z ∈ X.cone) :
    z ∈ X.coneTangentSpace z := by
  rw [SmoothProjectiveVariety.mem_coneTangentSpace_iff]
  rintro F ⟨m, hm⟩ hvan
  rw [fderiv_mvPolynomial_eval_self hm z, hvan z hz, mul_zero]

lemma SmoothProjectiveVariety.smul_mem_coneTangentSpace {N d : ℕ} (X : SmoothProjectiveVariety N d) (c : ℂ) {z v : Fin (N + 1) → ℂ}
    (hv : v ∈ X.coneTangentSpace z) :
    c • v ∈ X.coneTangentSpace (c • z) := by
  rw [SmoothProjectiveVariety.mem_coneTangentSpace_iff] at hv ⊢
  rintro F ⟨m, hm⟩ hvan
  rw [fderiv_mvPolynomial_eval_smul hm c z v, hv F ⟨m, hm⟩ hvan, mul_zero]

lemma SmoothProjectiveVariety.fderiv_mem_coneTangentSpace_of_mapsTo_cone {N d : ℕ} (X : SmoothProjectiveVariety N d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : E → Fin (N + 1) → ℂ} {B : Set E} (hB : IsOpen B)
    (hγ_diff : DifferentiableOn ℂ γ B) (hγ_cone : ∀ y ∈ B, γ y ∈ X.cone)
    {y : E} (hy : y ∈ B) (u : E) :
    fderiv ℂ γ y u ∈ X.coneTangentSpace (γ y) := by
  rw [SmoothProjectiveVariety.mem_coneTangentSpace_iff]
  rintro G _ hGvan
  have hcomp_zero : (fun t => MvPolynomial.eval (γ t) G) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hB.mem_nhds hy) fun t ht => hGvan (γ t) (hγ_cone t ht)
  have hf1 : HasFDerivAt (fun t => MvPolynomial.eval (γ t) G)
      ((fderiv ℂ (fun w => MvPolynomial.eval w G) (γ y)).comp (fderiv ℂ γ y)) y :=
    ((mvPolynomial_differentiable_eval G) (γ y)).hasFDerivAt.comp y
      (hγ_diff.differentiableAt (hB.mem_nhds hy)).hasFDerivAt
  have hf2 : HasFDerivAt (fun t => MvPolynomial.eval (γ t) G) 0 y :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) y).congr_of_eventuallyEq hcomp_zero
  have heq := hf1.unique hf2
  exact congrArg (fun L : E →L[ℂ] ℂ => L u) heq

theorem SmoothProjectiveVariety.coneTangentSpace_eq_local {N d : ℕ} (X : SmoothProjectiveVariety N d) {z : Fin (N + 1) → ℂ} (hz : z ∈ X.cone)
    {W : Set (Fin (N + 1) → ℂ)} {F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ}
    (hW : IsOpen W) (hzW : z ∈ W)
    (hFhom : ∀ j, ∃ m, (F j).IsHomogeneous m)
    (hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0)
    (hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0)
    (hFli : LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)) :
    X.coneTangentSpace z =
      ⨅ j : Fin (N - d), LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z).toLinearMap := by
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
  have hker_eq : LinearMap.ker Φ'.toLinearMap =
      ⨅ j : Fin (N - d), LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z).toLinearMap := by
    ext v
    simp [Φ', funext_iff]
  rw [← hker_eq]
  apply le_antisymm
  · intro v hv
    rw [hker_eq, Submodule.mem_iInf]
    intro j
    exact (SmoothProjectiveVariety.mem_coneTangentSpace_iff X).mp hv (F j) (hFhom j) (hFvan j)
  · obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
      X.localConeParam hz hW hzW hFvan hFiff hFli
    intro v hv
    have hdiff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
    have hmem := X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hdiff
      (fun y hy => (hγmaps y hy).2) h0B ⟨v, hv⟩
    rw [hγ0, hγstrict.hasFDerivAt.fderiv] at hmem
    exact hmem

structure HolForm {N d : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) (p : ℕ) where
  toFun : ∀ z ∈ X.coneOfOpen U, AlternatingMap ℂ (X.coneTangentSpace z) ℂ (Fin p)
  horizontal : ∀ z (hz : z ∈ X.coneOfOpen U) (v : Fin p → X.coneTangentSpace z),
    (∃ i, (v i : Fin (N + 1) → ℂ) = z) → toFun z hz v = 0
  invariant : ∀ (c : ℂ) (hc : c ≠ 0) z (hz : z ∈ X.coneOfOpen U)
    (v : Fin p → X.coneTangentSpace z),
    toFun (c • z) (X.smul_mem_coneOfOpen hc hz)
      (fun i => ⟨c • (v i : Fin (N + 1) → ℂ), X.smul_mem_coneTangentSpace c (v i).2⟩) =
      toFun z hz v
  locallyHolomorphic : ∀ z₀ ∈ X.coneOfOpen U,
    ∃ (W : Set (Fin (N + 1) → ℂ))
      (η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ),
      IsOpen W ∧ z₀ ∈ W ∧ AnalyticOnNhd ℂ η W ∧
      ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W → ∀ v : Fin p → X.coneTangentSpace z,
        toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ))

@[ext]
theorem HolForm.ext {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} {ω₁ ω₂ : HolForm X U p}
    (h : ∀ z (hz : z ∈ X.coneOfOpen U) (v : Fin p → X.coneTangentSpace z),
      ω₁.toFun z hz v = ω₂.toFun z hz v) : ω₁ = ω₂ := by
  cases ω₁
  cases ω₂
  congr
  funext z hz
  ext v
  exact h z hz v

noncomputable instance {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} : Zero (HolForm X U p) where
  zero :=
    { toFun := fun _ _ => 0
      horizontal := fun _ _ _ _ => rfl
      invariant := fun _ _ _ _ _ => rfl
      locallyHolomorphic := fun _ _ =>
        ⟨Set.univ, 0, isOpen_univ, trivial, analyticOnNhd_const, fun _ _ _ _ => rfl⟩ }

noncomputable instance {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} : Add (HolForm X U p) where
  add ω₁ ω₂ :=
    { toFun := fun z hz => ω₁.toFun z hz + ω₂.toFun z hz
      horizontal := fun z hz v hv => by
        simp [ω₁.horizontal z hz v hv, ω₂.horizontal z hz v hv]
      invariant := fun c hc z hz v => by
        simp [ω₁.invariant c hc z hz v, ω₂.invariant c hc z hz v]
      locallyHolomorphic := fun z₀ hz₀ => by
        obtain ⟨W₁, η₁, hW₁, hz₁, hd₁, heq₁⟩ := ω₁.locallyHolomorphic z₀ hz₀
        obtain ⟨W₂, η₂, hW₂, hz₂, hd₂, heq₂⟩ := ω₂.locallyHolomorphic z₀ hz₀
        exact ⟨W₁ ∩ W₂, fun z => η₁ z + η₂ z, hW₁.inter hW₂, ⟨hz₁, hz₂⟩,
          (hd₁.mono inter_subset_left).add (hd₂.mono inter_subset_right),
          fun z hzU ⟨hzW₁, hzW₂⟩ v => by
            simp [heq₁ z hzU hzW₁ v, heq₂ z hzU hzW₂ v]⟩ }

noncomputable instance {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} : Neg (HolForm X U p) where
  neg ω :=
    { toFun := fun z hz => -ω.toFun z hz
      horizontal := fun z hz v hv => by simp [ω.horizontal z hz v hv]
      invariant := fun c hc z hz v => by simp [ω.invariant c hc z hz v]
      locallyHolomorphic := fun z₀ hz₀ => by
        obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ hz₀
        exact ⟨W, fun z => -η z, hW, hzW, hd.neg,
          fun z hzU hzw v => by simp [heq z hzU hzw v]⟩ }

noncomputable instance {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} : Sub (HolForm X U p) where
  sub ω₁ ω₂ := ω₁ + (-ω₂)

@[simp] lemma HolForm.zero_toFun {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (0 : HolForm X U p).toFun z hz = 0 := rfl

@[simp] lemma HolForm.add_toFun {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} (ω₁ ω₂ : HolForm X U p) (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (ω₁ + ω₂).toFun z hz = ω₁.toFun z hz + ω₂.toFun z hz := rfl

@[simp] lemma HolForm.neg_toFun {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} (ω : HolForm X U p) (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (-ω).toFun z hz = -ω.toFun z hz := rfl

noncomputable instance {N d : ℕ} {X : SmoothProjectiveVariety N d} {U : Opens X.topCat} {p : ℕ} : AddCommGroup (HolForm X U p) where
  add_assoc a b c := by ext z hz v; simp [add_assoc]
  zero_add a := by ext z hz v; simp
  add_zero a := by ext z hz v; simp
  add_comm a b := by ext z hz v; simp [add_comm]
  neg_add_cancel a := by ext z hz v; simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable def HolForm.restrict {N d : ℕ} {X : SmoothProjectiveVariety N d} {U V : Opens X.topCat} {p : ℕ} (h : U ≤ V) (ω : HolForm X V p) : HolForm X U p where
  toFun z hz := ω.toFun z (X.coneOfOpen_mono h hz)
  horizontal z hz v hv := ω.horizontal z (X.coneOfOpen_mono h hz) v hv
  invariant c hc z hz v := ω.invariant c hc z (X.coneOfOpen_mono h hz) v
  locallyHolomorphic z₀ hz₀ := by
    obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ (X.coneOfOpen_mono h hz₀)
    exact ⟨W, η, hW, hzW, hd, fun z hzU hzw v => heq z (X.coneOfOpen_mono h hzU) hzw v⟩

@[simp]
lemma HolForm.restrict_toFun {N d : ℕ} {X : SmoothProjectiveVariety N d} {U V : Opens X.topCat} {p : ℕ} (h : U ≤ V) (ω : HolForm X V p) (z : Fin (N + 1) → ℂ)
    (hz : z ∈ X.coneOfOpen U) :
    (ω.restrict h).toFun z hz = ω.toFun z (X.coneOfOpen_mono h hz) := rfl

noncomputable def HolForm.restrictAddHom {N d : ℕ} {X : SmoothProjectiveVariety N d} {U V : Opens X.topCat} {p : ℕ} (h : U ≤ V) : HolForm X V p →+ HolForm X U p where
  toFun := HolForm.restrict h
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def holFormPresheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{0} X.topCat where
  obj U := AddCommGrpCat.of (HolForm X U.unop p)
  map f := AddCommGrpCat.ofHom (HolForm.restrictAddHom (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isSheaf_holFormPresheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    (holFormPresheaf X p).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  have hex : ∀ z ∈ X.coneOfOpen (iSup U), ∃ i : ι, z ∈ X.coneOfOpen (U i) := by
    intro z hz
    rw [X.coneOfOpen_iSup] at hz
    exact Set.mem_iUnion.mp hz
  have hagree : ∀ (i j : ι) (z : Fin (N + 1) → ℂ)
      (hi : z ∈ X.coneOfOpen (U i)) (hj : z ∈ X.coneOfOpen (U j)),
      (sf i : HolForm X (U i) p).toFun z hi = (sf j : HolForm X (U j) p).toFun z hj := by
    intro i j z hi hj
    have hinf : z ∈ X.coneOfOpen (U i ⊓ U j) := ⟨hi.1, hi.2.1, ⟨hi.2.2, hj.2.2⟩⟩
    have hc := hcompat i j
    have h1 := congrArg (fun ω : HolForm X (U i ⊓ U j) p => ω.toFun z hinf) hc
    exact h1
  let s : HolForm X (iSup U) p :=
    { toFun := fun z hz =>
        let i := (hex z hz).choose
        (sf i : HolForm X (U i) p).toFun z (hex z hz).choose_spec
      horizontal := fun z hz v hv =>
        (sf (hex z hz).choose : HolForm X (U (hex z hz).choose) p).horizontal
          z (hex z hz).choose_spec v hv
      invariant := fun c hc z hz v => by
        let i := (hex z hz).choose
        have hi : z ∈ X.coneOfOpen (U i) := (hex z hz).choose_spec
        have hci : c • z ∈ X.coneOfOpen (U i) := X.smul_mem_coneOfOpen hc hi
        have hcz_eq := hagree (hex (c • z) (X.smul_mem_coneOfOpen hc hz)).choose i (c • z)
          (hex (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec hci
        rw [hcz_eq]
        exact (sf i : HolForm X (U i) p).invariant c hc z hi v
      locallyHolomorphic := fun z₀ hz₀ => by
        let i := (hex z₀ hz₀).choose
        have hi : z₀ ∈ X.coneOfOpen (U i) := (hex z₀ hz₀).choose_spec
        obtain ⟨W₁, η, hW₁, hz₁, hd, heq⟩ :=
          (sf i : HolForm X (U i) p).locallyHolomorphic z₀ hi
        obtain ⟨W₂, hW₂, hz₂, _, hW₂_cone⟩ := X.exists_open_nhds_coneOfOpen (U i) hi
        refine ⟨W₁ ∩ W₂, η, hW₁.inter hW₂, ⟨hz₁, hz₂⟩, hd.mono inter_subset_left, ?_⟩
        intro z hzU ⟨hzw₁, hzw₂⟩ v
        have hzi : z ∈ X.coneOfOpen (U i) :=
          hW₂_cone z hzw₂ (X.coneOfOpen_subset_cone (iSup U) hzU)
        have hzeq := hagree (hex z hzU).choose i z (hex z hzU).choose_spec hzi
        rw [hzeq]
        exact heq z hzi hzw₁ v }
  refine ⟨s, ?_, ?_⟩
  · intro i
    apply HolForm.ext
    intro z hz v
    change s.toFun z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz) v =
      (sf i : HolForm X (U i) p).toFun z hz v
    have hzeq := hagree (hex z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz)).choose i z
      (hex z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz)).choose_spec hz
    exact congrArg (fun α => α v) hzeq
  · intro t ht
    apply HolForm.ext
    intro z hz v
    obtain ⟨i, hi⟩ := hex z hz
    have hti := congrArg (fun ω : HolForm X (U i) p => ω.toFun z hi v) (ht i)
    have hsi := hagree (hex z hz).choose i z (hex z hz).choose_spec hi
    change (t : HolForm X (iSup U) p).toFun z hz v =
      (sf (hex z hz).choose : HolForm X (U (hex z hz).choose) p).toFun z
        (hex z hz).choose_spec v
    rw [congrArg (fun α => α v) hsi]
    exact hti

noncomputable def holFormSheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{0} X.topCat :=
  ⟨holFormPresheaf X p, isSheaf_holFormPresheaf X p⟩

private lemma alternatingMap_add_smul_eq {T : Type*} [AddCommGroup T] [Module ℂ T] {p : ℕ}
    (α : AlternatingMap ℂ T ℂ (Fin p)) (zT : T)
    (hhor : ∀ u : Fin p → T, (∃ i, u i = zT) → α u = 0)
    (a : Fin p → ℂ) (u : Fin p → T) :
    α (fun i => a i • zT + u i) = α u := by
  let w : ℕ → Fin p → T := fun k i => if i.val < k then u i else a i • zT + u i
  have hstep : ∀ k : ℕ, k ≤ p → α (w 0) = α (w k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      let j : Fin p := ⟨k, hk⟩
      have hwk : w k = Function.update (w (k + 1)) j (a j • zT + u j) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [w, j]
        · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          simp [Function.update_of_ne hij, w, hiff]
      have hwk1 : w (k + 1) = Function.update (w (k + 1)) j (u j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [w, j]
        · simp [Function.update_of_ne hij]
      rw [hwk, α.map_update_add, α.map_update_smul]
      have hz0 : α (Function.update (w (k + 1)) j zT) = 0 :=
        hhor _ ⟨j, by simp⟩
      rw [hz0, smul_zero, zero_add, ← hwk1]
  have h0 : w 0 = fun i => a i • zT + u i := by
    ext i; simp [w]
  have hp : w p = u := by
    ext i; simp [w, i.isLt]
  rw [← h0, ← hp]
  exact hstep p le_rfl

private lemma extDeriv_eq_of_eq_on_cone {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W₁ W₂ : Set (Fin (N + 1) → ℂ)}
    {η₁ η₂ : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW₁ : IsOpen W₁) (hz₁ : z₀ ∈ W₁) (hd₁ : DifferentiableOn ℂ η₁ W₁)
    (hW₂ : IsOpen W₂) (hz₂ : z₀ ∈ W₂) (hd₂ : DifferentiableOn ℂ η₂ W₂)
    (hagree : ∀ z ∈ X.coneOfOpen U, z ∈ W₁ → z ∈ W₂ →
      ∀ v : Fin p → X.coneTangentSpace z,
        η₁ z (fun i => (v i : Fin (N + 1) → ℂ)) = η₂ z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀) :
    extDeriv η₁ z₀ (fun i => (v i : Fin (N + 1) → ℂ)) =
      extDeriv η₂ z₀ (fun i => (v i : Fin (N + 1) → ℂ)) := by
  obtain ⟨W₀, F, hW₀, hzW₀, _, hFhom, hFvan_mk, hFiff_mk, hFli⟩ := X.isSmooth z₀ hz₀.1 hz₀.2.1
  have hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0 :=
    fun j w ⟨hw, hwx⟩ => hFvan_mk j w hw hwx
  obtain ⟨W_U, hWU, hzWU, _, hWU_cone⟩ := X.exists_open_nhds_coneOfOpen U hz₀
  let W := W₀ ∩ W₁ ∩ W₂ ∩ W_U
  have hW : IsOpen W := ((hW₀.inter hW₁).inter hW₂).inter hWU
  have hzW : z₀ ∈ W := ⟨⟨⟨hzW₀, hz₁⟩, hz₂⟩, hzWU⟩
  have hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0 :=
    fun w hw => hFiff_mk w hw.1.1.1
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => MvPolynomial.eval w (F j)) z₀
  have hT_eq : X.coneTangentSpace z₀ = LinearMap.ker Φ'.toLinearMap := by
    rw [X.coneTangentSpace_eq_local (X.coneOfOpen_subset_cone U hz₀) hW₀ hzW₀ hFhom hFvan
      hFiff_mk hFli]
    ext w
    simp [Φ', funext_iff]
  obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
    X.localConeParam (X.coneOfOpen_subset_cone U hz₀) hW hzW hFvan hFiff hFli
  have hγ_diff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
  have hγ_cd0 : ContDiffAt ℂ (2 : WithTop ℕ∞) γ 0 := hγcd.contDiffAt (hBopen.mem_nhds h0B)

  have hpull_eq :
      (fun y => (η₁ (γ y)).compContinuousLinearMap (fderiv ℂ γ y)) =ᶠ[𝓝 (0 : Φ'.ker)]
      (fun y => (η₂ (γ y)).compContinuousLinearMap (fderiv ℂ γ y)) := by
    refine Filter.eventually_of_mem (hBopen.mem_nhds h0B) fun y hy => ?_
    ext u
    have hyW : γ y ∈ W := (hγmaps y hy).1
    have hyC : γ y ∈ X.cone := (hγmaps y hy).2
    have hyU : γ y ∈ X.coneOfOpen U := hWU_cone (γ y) hyW.2 hyC
    have hu_mem : ∀ i : Fin p, fderiv ℂ γ y (u i) ∈ X.coneTangentSpace (γ y) :=
      fun i => X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hγ_diff
        (fun t ht => (hγmaps t ht).2) hy (u i)
    exact hagree (γ y) hyU hyW.1.1.2 hyW.1.2 (fun i => ⟨fderiv ℂ γ y (u i), hu_mem i⟩)
  have hext_eq := hpull_eq.extDeriv_eq
  have hpb1 := extDeriv_pullback (ω := η₁) (f := γ) (r := (2 : WithTop ℕ∞))
    (by rw [hγ0]; exact hd₁.differentiableAt (hW₁.mem_nhds hz₁)) hγ_cd0 (by simp)
  have hpb2 := extDeriv_pullback (ω := η₂) (f := γ) (r := (2 : WithTop ℕ∞))
    (by rw [hγ0]; exact hd₂.differentiableAt (hW₂.mem_nhds hz₂)) hγ_cd0 (by simp)
  rw [hpb1, hpb2, hγ0, hγstrict.hasFDerivAt.fderiv] at hext_eq
  let u : Fin (p + 1) → Φ'.ker := fun i => ⟨(v i : Fin (N + 1) → ℂ), hT_eq ▸ (v i).2⟩
  exact congrArg (fun α : Φ'.ker [⋀^Fin (p + 1)]→L[ℂ] ℂ => α u) hext_eq

private lemma extDeriv_horizontal_of_basic {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} (ω : HolForm X U p)
    {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W₁ : Set (Fin (N + 1) → ℂ)}
    {η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW₁ : IsOpen W₁) (hz₁ : z₀ ∈ W₁) (hd₁ : DifferentiableOn ℂ η W₁)
    (heq₁ : ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W₁ → ∀ v : Fin p → X.coneTangentSpace z,
      ω.toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀)
    (hv : ∃ i, (v i : Fin (N + 1) → ℂ) = z₀) :
    extDeriv η z₀ (fun k => (v k : Fin (N + 1) → ℂ)) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hv
  obtain ⟨W₀, F, hW₀, hzW₀, _, hFhom, hFvan_mk, hFiff_mk, hFli⟩ := X.isSmooth z₀ hz₀.1 hz₀.2.1
  have hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0 :=
    fun j w ⟨hw, hwx⟩ => hFvan_mk j w hw hwx
  obtain ⟨W_U, hWU, hzWU, _, hWU_cone⟩ := X.exists_open_nhds_coneOfOpen U hz₀
  let W := W₀ ∩ W₁ ∩ W_U
  have hW : IsOpen W := (hW₀.inter hW₁).inter hWU
  have hzW : z₀ ∈ W := ⟨⟨hzW₀, hz₁⟩, hzWU⟩
  have hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0 :=
    fun w hw => hFiff_mk w hw.1.1
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => MvPolynomial.eval w (F j)) z₀
  have hT_eq : X.coneTangentSpace z₀ = LinearMap.ker Φ'.toLinearMap := by
    rw [X.coneTangentSpace_eq_local (X.coneOfOpen_subset_cone U hz₀) hW₀ hzW₀ hFhom hFvan
      hFiff_mk hFli]
    ext w
    simp [Φ', funext_iff]
  obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
    X.localConeParam (X.coneOfOpen_subset_cone U hz₀) hW hzW hFvan hFiff hFli
  have hγ_diff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
  have hγ_cd0 : ContDiffAt ℂ (2 : WithTop ℕ∞) γ 0 := hγcd.contDiffAt (hBopen.mem_nhds h0B)

  let Ψ : ℂ × Φ'.ker → (Fin (N + 1) → ℂ) := fun q => q.1 • γ q.2
  have hΨ_pt : Ψ (1, 0) = z₀ := by simp [Ψ, hγ0]
  have hΨ_cd : ContDiffAt ℂ (2 : WithTop ℕ∞) Ψ (1, 0) :=
    contDiffAt_fst.smul (hγ_cd0.comp (1, (0 : Φ'.ker)) contDiffAt_snd)
  have hΨ_fderiv : ∀ (t : ℂ) {y : Φ'.ker} (_ : y ∈ B) (a : ℂ) (u : Φ'.ker),
      fderiv ℂ Ψ (t, y) (a, u) = t • fderiv ℂ γ y u + a • γ y := by
    intro t y hy a u
    have h1 : HasFDerivAt (fun q : ℂ × Φ'.ker => q.1) (ContinuousLinearMap.fst ℂ ℂ Φ'.ker) (t, y) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × Φ'.ker => γ q.2)
        ((fderiv ℂ γ y).comp (ContinuousLinearMap.snd ℂ ℂ Φ'.ker)) (t, y) :=
      (hγ_diff.differentiableAt (hBopen.mem_nhds hy)).hasFDerivAt.comp (t, y) hasFDerivAt_snd
    have hsmul : HasFDerivAt Ψ
        (t • ((fderiv ℂ γ y).comp (ContinuousLinearMap.snd ℂ ℂ Φ'.ker)) +
          (ContinuousLinearMap.fst ℂ ℂ Φ'.ker).smulRight (γ y)) (t, y) := h1.smul h2
    rw [hsmul.fderiv]
    rfl

  let π₂ : (ℂ × Φ'.ker) →L[ℂ] Φ'.ker := ContinuousLinearMap.snd ℂ ℂ Φ'.ker
  let θ : Φ'.ker → Φ'.ker [⋀^Fin p]→L[ℂ] ℂ :=
    fun y => (η (γ y)).compContinuousLinearMap (fderiv ℂ γ y)
  have hθ_diff : DifferentiableAt ℂ θ 0 := by
    have h1 : DifferentiableAt ℂ (fun y => η (γ y)) 0 :=
      (hd₁.differentiableAt (hW₁.mem_nhds (hγ0.symm ▸ hz₁))).comp 0 hγstrict.differentiableAt
    have h2 : DifferentiableAt ℂ (fderiv ℂ γ) 0 :=
      (hγ_cd0.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt (by simp)
    exact h1.continuousAlternatingMapCompContinuousLinearMap h2

  have hpull_eq :
      (fun q : ℂ × Φ'.ker => (η (Ψ q)).compContinuousLinearMap (fderiv ℂ Ψ q)) =ᶠ[𝓝 (1, 0)]
      (fun q : ℂ × Φ'.ker => (θ (π₂ q)).compContinuousLinearMap (fderiv ℂ π₂ q)) := by
    have hev_ne : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), q.1 ≠ 0 :=
      continuousAt_fst.eventually (isOpen_ne.mem_nhds one_ne_zero)
    have hev_B : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), q.2 ∈ B :=
      continuousAt_snd.eventually (hBopen.mem_nhds h0B)
    have hev_W1 : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), Ψ q ∈ W₁ :=
      hΨ_cd.continuousAt.eventually (hW₁.mem_nhds (hΨ_pt.symm ▸ hz₁))
    filter_upwards [hev_ne, hev_B, hev_W1] with q hq_ne hqB hqW1
    rcases q with ⟨t, y⟩
    dsimp only at hq_ne hqB hqW1
    have hyW : γ y ∈ W := (hγmaps y hqB).1
    have hyC : γ y ∈ X.cone := (hγmaps y hqB).2
    have hyU : γ y ∈ X.coneOfOpen U := hWU_cone (γ y) hyW.2 hyC
    have htyU : t • γ y ∈ X.coneOfOpen U := X.smul_mem_coneOfOpen hq_ne hyU
    have htyC : t • γ y ∈ X.cone := X.coneOfOpen_subset_cone U htyU
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv]
    change η (t • γ y) (fun k => fderiv ℂ Ψ (t, y) (w k)) =
      η (γ y) (fun k => fderiv ℂ γ y (w k).2)
    have hu_mem : ∀ k : Fin p, fderiv ℂ γ y (w k).2 ∈ X.coneTangentSpace (γ y) :=
      fun k => X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hγ_diff
        (fun s hs => (hγmaps s hs).2) hqB (w k).2
    have harg_eq : (fun k : Fin p => fderiv ℂ Ψ (t, y) (w k)) =
        fun k : Fin p =>
          (((w k).1 * t⁻¹) • (t • γ y) + t • fderiv ℂ γ y (w k).2) := by
      ext k j
      rw [show fderiv ℂ Ψ (t, y) (w k) = t • fderiv ℂ γ y (w k).2 + (w k).1 • γ y from
        hΨ_fderiv t hqB (w k).1 (w k).2]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one, add_comm]
    rw [harg_eq]
    let zT : X.coneTangentSpace (t • γ y) := ⟨t • γ y, X.mem_coneTangentSpace_self (t • γ y) htyC⟩
    let uT : Fin p → X.coneTangentSpace (t • γ y) :=
      fun k => ⟨t • fderiv ℂ γ y (w k).2, X.smul_mem_coneTangentSpace t (hu_mem k)⟩
    have h1 := heq₁ (t • γ y) htyU hqW1 (fun k => ((w k).1 * t⁻¹) • zT + uT k)
    have h2 := heq₁ (γ y) hyU hyW.1.2 (fun k => ⟨fderiv ℂ γ y (w k).2, hu_mem k⟩)
    change η (t • γ y) (fun k => (((w k).1 * t⁻¹) • zT + uT k : X.coneTangentSpace (t • γ y))) =
      η (γ y) (fun k => (⟨fderiv ℂ γ y (w k).2, hu_mem k⟩ : X.coneTangentSpace (γ y)))
    rw [← h1, ← h2]
    rw [alternatingMap_add_smul_eq (ω.toFun (t • γ y) htyU) zT
      (fun u hu => ω.horizontal (t • γ y) htyU u
        (by obtain ⟨j, hj⟩ := hu; exact ⟨j, congrArg Subtype.val hj⟩))]
    exact ω.invariant t hq_ne (γ y) hyU (fun k => ⟨fderiv ℂ γ y (w k).2, hu_mem k⟩)
  have hext_eq := hpull_eq.extDeriv_eq
  have hpbΨ := extDeriv_pullback (ω := η) (f := Ψ) (x := ((1 : ℂ), (0 : Φ'.ker)))
    (r := (2 : WithTop ℕ∞))
    (by rw [hΨ_pt]; exact hd₁.differentiableAt (hW₁.mem_nhds hz₁)) hΨ_cd (by simp)
  have hpbπ := extDeriv_pullback (ω := θ) (f := π₂) (x := ((1 : ℂ), (0 : Φ'.ker)))
    (r := (2 : WithTop ℕ∞))
    (by simpa [π₂] using hθ_diff) π₂.contDiff.contDiffAt (by simp)
  rw [hpbΨ, hpbπ, hΨ_pt] at hext_eq

  let w : Fin (p + 1) → ℂ × Φ'.ker :=
    fun k => if k = i₀ then (1, 0) else (0, ⟨(v k : Fin (N + 1) → ℂ), hT_eq ▸ (v k).2⟩)
  have happ := congrArg (fun α : (ℂ × Φ'.ker) [⋀^Fin (p + 1)]→L[ℂ] ℂ => α w) hext_eq
  have hlhs : (fun k => fderiv ℂ Ψ (1, 0) (w k)) = fun k => (v k : Fin (N + 1) → ℂ) := by
    ext k j
    by_cases hk : k = i₀
    · subst hk
      have h1 := hΨ_fderiv 1 h0B 1 0
      simp only [w, ↓reduceIte, h1, map_zero, smul_zero, zero_add, one_smul, hγ0, hi₀]
    · have h1 := hΨ_fderiv 1 h0B 0 ⟨(v k : Fin (N + 1) → ℂ), hT_eq ▸ (v k).2⟩
      simp only [w, hk, ↓reduceIte, h1, zero_smul, add_zero, one_smul,
        hγstrict.hasFDerivAt.fderiv, Submodule.coe_subtypeL, Submodule.coe_subtype]
  have hrhs : ((extDeriv θ (π₂ (1, 0))).compContinuousLinearMap (fderiv ℂ π₂ (1, 0))) w = 0 := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv]
    exact (extDeriv θ (π₂ (1, 0))).map_coord_zero i₀ (by simp [w, π₂])
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hlhs] at happ
  exact happ.trans hrhs

private theorem hodgeAnalyticExtDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℕ} {η : E → E [⋀^Fin p]→L[ℂ] ℂ} {W : Set E}
    (hW : IsOpen W) (hη : AnalyticOnNhd ℂ η W) :
    AnalyticOnNhd ℂ (extDeriv η) W :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ E ℂ).comp_analyticOnNhd
    (hη.fderiv_of_isOpen hW)

noncomputable def holExtDerivSection {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (p : ℕ) (ω : HolForm X U p) : HolForm X U (p + 1) where
  toFun z hz :=
    let η := (ω.locallyHolomorphic z hz).choose_spec.choose
    (extDeriv η z).toAlternatingMap.compLinearMap (X.coneTangentSpace z).subtype
  horizontal z hz v hv := by
    let hspec := (ω.locallyHolomorphic z hz).choose_spec.choose_spec
    exact extDeriv_horizontal_of_basic X ω hz hspec.1 hspec.2.1 hspec.2.2.1.differentiableOn hspec.2.2.2 v hv
  invariant c hc z hz v := by
    let W₂ := (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose
    let η₂ := (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec.choose
    have hspec₂ :=
      (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec.choose_spec
    let W₁ := (ω.locallyHolomorphic z hz).choose
    let η₁ := (ω.locallyHolomorphic z hz).choose_spec.choose
    have hspec₁ := (ω.locallyHolomorphic z hz).choose_spec.choose_spec

    let L : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) := c • ContinuousLinearMap.id ℂ _
    let W' : Set (Fin (N + 1) → ℂ) := L ⁻¹' W₂
    let η' : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
      fun w => (η₂ (L w)).compContinuousLinearMap L
    have hW' : IsOpen W' := hspec₂.1.preimage L.continuous
    have hzW' : z ∈ W' := hspec₂.2.1
    have hd' : DifferentiableOn ℂ η' W' := by
      intro w hw
      have h1 : DifferentiableAt ℂ (fun y => η₂ (L y)) w :=
        (hspec₂.2.2.1.differentiableOn.differentiableAt (hspec₂.1.mem_nhds hw)).comp w L.differentiableAt
      have h2 : DifferentiableAt ℂ (fun _ : Fin (N + 1) → ℂ => L) w := differentiableAt_const L
      exact (h1.continuousAlternatingMapCompContinuousLinearMap h2).differentiableWithinAt
    have hagree : ∀ w ∈ X.coneOfOpen U, w ∈ W₁ → w ∈ W' →
        ∀ u : Fin p → X.coneTangentSpace w,
          η₁ w (fun i => (u i : Fin (N + 1) → ℂ)) = η' w (fun i => (u i : Fin (N + 1) → ℂ)) := by
      intro w hwU hw₁ hw' u
      rw [← hspec₁.2.2.2 w hwU hw₁ u]
      have hcwU : c • w ∈ X.coneOfOpen U := X.smul_mem_coneOfOpen hc hwU
      have h2 := hspec₂.2.2.2 (c • w) hcwU hw'
        (fun i => ⟨c • (u i : Fin (N + 1) → ℂ), X.smul_mem_coneTangentSpace c (u i).2⟩)
      rw [ω.invariant c hc w hwU u] at h2
      simpa [η', L, Function.comp_def] using h2
    have hwd := extDeriv_eq_of_eq_on_cone X hz hspec₁.1 hspec₁.2.1 hspec₁.2.2.1.differentiableOn hW' hzW' hd' hagree v
    have hpb := extDeriv_pullback (ω := η₂) (f := L) (x := z) (r := (2 : WithTop ℕ∞))
      (hspec₂.2.2.1.differentiableOn.differentiableAt (hspec₂.1.mem_nhds hspec₂.2.1))
      L.contDiff.contDiffAt (by simp)
    have hpb_eq : extDeriv η' z = (extDeriv η₂ (c • z)).compContinuousLinearMap L := by
      have hfL : ∀ x, fderiv ℂ L x = L := fun x => L.fderiv
      have hLz : L z = c • z := by simp [L]
      rw [hLz] at hpb
      simpa [η', hfL] using hpb
    change extDeriv η₂ (c • z) (fun i => c • (v i : Fin (N + 1) → ℂ)) =
      extDeriv η₁ z (fun i => (v i : Fin (N + 1) → ℂ))
    rw [hwd, hpb_eq]
    rfl
  locallyHolomorphic z₀ hz₀ := by
    obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ hz₀
    refine ⟨W, extDeriv η, hW, hzW, hodgeAnalyticExtDeriv hW hd, ?_⟩
    intro z hzU hzW' v
    let W₁ := (ω.locallyHolomorphic z hzU).choose
    let η₁ := (ω.locallyHolomorphic z hzU).choose_spec.choose
    have hspec₁ := (ω.locallyHolomorphic z hzU).choose_spec.choose_spec
    exact extDeriv_eq_of_eq_on_cone X hzU hspec₁.1 hspec₁.2.1 hspec₁.2.2.1.differentiableOn hW hzW' hd.differentiableOn
      (fun w hwU hw₁ hw u => by rw [← hspec₁.2.2.2 w hwU hw₁ u, heq w hwU hw u]) v

lemma holExtDerivSection_apply_eq {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} (ω : HolForm X U p) {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W : Set (Fin (N + 1) → ℂ)}
    {η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW : IsOpen W) (hzW : z₀ ∈ W) (hd : DifferentiableOn ℂ η W)
    (heq : ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W → ∀ v : Fin p → X.coneTangentSpace z,
      ω.toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀) :
    (holExtDerivSection X U p ω).toFun z₀ hz₀ v =
      extDeriv η z₀ (fun i => (v i : Fin (N + 1) → ℂ)) := by
  let hspec := (ω.locallyHolomorphic z₀ hz₀).choose_spec.choose_spec
  exact extDeriv_eq_of_eq_on_cone X hz₀ hspec.1 hspec.2.1 hspec.2.2.1.differentiableOn hW hzW hd
    (fun w hwU hw₁ hw u => by rw [← hspec.2.2.2 w hwU hw₁ u, heq w hwU hw u]) v

lemma holExtDerivSection_zero {N d p : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) :
    holExtDerivSection X U p 0 = 0 := by
  ext z hz v
  rw [holExtDerivSection_apply_eq X 0 hz isOpen_univ trivial (differentiableOn_const 0)
    (fun _ _ _ _ => rfl)]
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma holExtDerivSection_add {N d p : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat)
    (ω₁ ω₂ : HolForm X U p) :
    holExtDerivSection X U p (ω₁ + ω₂) =
      holExtDerivSection X U p ω₁ + holExtDerivSection X U p ω₂ := by
  ext z hz v
  obtain ⟨W₁, η₁, hW₁, hz₁, hd₁, heq₁⟩ := ω₁.locallyHolomorphic z hz
  obtain ⟨W₂, η₂, hW₂, hz₂, hd₂, heq₂⟩ := ω₂.locallyHolomorphic z hz
  have hd12 : DifferentiableOn ℂ (η₁ + η₂) (W₁ ∩ W₂) :=
    (hd₁.differentiableOn.mono inter_subset_left).add (hd₂.differentiableOn.mono inter_subset_right)
  rw [holExtDerivSection_apply_eq X (ω₁ + ω₂) hz (hW₁.inter hW₂) ⟨hz₁, hz₂⟩ hd12
    (fun w hwU ⟨hw₁, hw₂⟩ u => by simp [heq₁ w hwU hw₁ u, heq₂ w hwU hw₂ u])]
  rw [HolForm.add_toFun, add_apply,
    holExtDerivSection_apply_eq X ω₁ hz hW₁ hz₁ hd₁.differentiableOn heq₁,
    holExtDerivSection_apply_eq X ω₂ hz hW₂ hz₂ hd₂.differentiableOn heq₂]
  rw [extDeriv_add (hd₁.differentiableOn.differentiableAt (hW₁.mem_nhds hz₁))
    (hd₂.differentiableOn.differentiableAt (hW₂.mem_nhds hz₂))]
  rfl

lemma holExtDerivSection_restrict {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U V : Opens X.topCat} (h : U ≤ V) (ω : HolForm X V p) :
    (holExtDerivSection X V p ω).restrict h = holExtDerivSection X U p (ω.restrict h) := by
  ext z hz v
  obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z (X.coneOfOpen_mono h hz)
  rw [HolForm.restrict_toFun,
    holExtDerivSection_apply_eq X ω (X.coneOfOpen_mono h hz) hW hzW hd.differentiableOn heq,
    holExtDerivSection_apply_eq X (ω.restrict h) hz hW hzW hd.differentiableOn
      (fun w hwU hww u => heq w (X.coneOfOpen_mono h hwU) hww u)]

lemma holExtDerivSection_comp_zero {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (ω : HolForm X U p) :
    holExtDerivSection X U (p + 1) (holExtDerivSection X U p ω) = 0 := by
  ext z hz v
  obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z hz
  have hcd : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) η W :=
    hd.contDiffOn hW.uniqueDiffOn
  have hd_ext := (hodgeAnalyticExtDeriv hW hd).differentiableOn
  rw [holExtDerivSection_apply_eq X (holExtDerivSection X U p ω) hz hW hzW hd_ext
    (fun w hwU hww u => holExtDerivSection_apply_eq X ω hwU hW hww hd.differentiableOn heq u)]
  have hcd_at : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) η z := hcd.contDiffAt (hW.mem_nhds hzW)
  have hdd := extDeriv_extDeriv_apply hcd_at (by simp)
  rw [hdd]
  rfl

noncomputable def holExtDerivAddHom {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (p : ℕ) : HolForm X U p →+ HolForm X U (p + 1) where
  toFun := holExtDerivSection X U p
  map_zero' := holExtDerivSection_zero X U
  map_add' := holExtDerivSection_add X U

noncomputable def holExtDeriv {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    holFormSheaf X p ⟶ holFormSheaf X (p + 1) :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (holExtDerivAddHom X U.unop p)
     naturality := fun U V f => by
       ext ω
       exact (holExtDerivSection_restrict X (leOfHom f.unop) ω).symm }⟩

theorem holExtDeriv_comp_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    holExtDeriv X p ≫ holExtDeriv X (p + 1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U ω
  exact holExtDerivSection_comp_zero X U.unop ω

noncomputable def holDeRhamObj {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ℤ → TopCat.Sheaf AddCommGrpCat.{0} X.topCat
  | Int.ofNat p => holFormSheaf X p
  | Int.negSucc _ => 0

noncomputable def holDeRhamDiff {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ∀ i j : ℤ, holDeRhamObj X i ⟶ holDeRhamObj X j
  | Int.ofNat p, Int.ofNat q =>
      if h : p + 1 = q then
        (holExtDeriv X p : holDeRhamObj X (Int.ofNat p) ⟶ holDeRhamObj X (Int.ofNat (p + 1))) ≫
          eqToHom (by rw [h]; rfl)
      else 0
  | _, _ => 0

noncomputable def holDeRhamComplex {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X.topCat) ℤ where
  X := holDeRhamObj X
  d := holDeRhamDiff X
  shape i j hij := by
    cases i with
    | ofNat p =>
      cases j with
      | ofNat q =>
        have hne : p + 1 ≠ q := by
          intro h
          apply hij
          change (p : ℤ) + 1 = (q : ℤ)
          exact_mod_cast h
        simp [holDeRhamDiff, hne]
      | negSucc _ => rfl
    | negSucc _ =>
      cases j <;> rfl
  d_comp_d' i j k hij hjk := by
    cases i with
    | ofNat p =>
      cases j with
      | ofNat q =>
        cases k with
        | ofNat r =>
          have hpq : p + 1 = q := by
            have h : (p : ℤ) + 1 = (q : ℤ) := hij
            omega
          have hqr : q + 1 = r := by
            have h : (q : ℤ) + 1 = (r : ℤ) := hjk
            omega
          subst hpq
          subst hqr
          simp only [holDeRhamDiff, ↓reduceDIte]
          exact holExtDeriv_comp_zero X p
        | negSucc _ => simp [holDeRhamDiff]
      | negSucc _ => simp [holDeRhamDiff]
    | negSucc _ => simp [holDeRhamDiff]

noncomputable def constHolForm {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (c : ℂ) : HolForm X U 0 where
  toFun z _ := AlternatingMap.constOfIsEmpty ℂ (X.coneTangentSpace z) (Fin 0) c
  horizontal _ _ _ := fun ⟨i, _⟩ => Fin.elim0 i
  invariant _ _ _ _ _ := by simp
  locallyHolomorphic _ _ :=
    ⟨Set.univ, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin (N + 1) → ℂ) (Fin 0) c,
      isOpen_univ, trivial, analyticOnNhd_const, fun _ _ _ _ => by simp⟩

noncomputable def constHolFormAddHom {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) : ℂ →+ HolForm X U 0 where
  toFun := constHolForm X U
  map_zero' := by ext z hz v; simp [constHolForm]
  map_add' c₁ c₂ := by ext z hz v; simp [constHolForm]

lemma holExtDerivSection_constHolForm {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (c : ℂ) :
    holExtDerivSection X U 0 (constHolForm X U c) = 0 := by
  ext z hz v
  rw [holExtDerivSection_apply_eq X (constHolForm X U c) hz isOpen_univ trivial
    (differentiableOn_const
      (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin (N + 1) → ℂ) (Fin 0) c))
    (fun _ _ _ _ => by simp [constHolForm])]
  rw [extDeriv_constOfIsEmpty, fderiv_const_apply]
  simp

noncomputable def constToHolFormZero {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    (constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℂ) ⟶ holFormSheaf X 0 :=
  ((constantSheafAdj (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
    Limits.isTerminalTop).homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm
    (AddCommGrpCat.ofHom (constHolFormAddHom X ⊤))

lemma constToHolFormZero_comp_extDeriv_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    constToHolFormZero X ≫ holExtDeriv X 0 = 0 := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
    Limits.isTerminalTop
  let g : AddCommGrpCat.of ℂ ⟶
      ((sheafSections (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj (op ⊤)).obj
        (holFormSheaf X 0) :=
    AddCommGrpCat.ofHom (constHolFormAddHom X ⊤)
  change (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm g ≫ holExtDeriv X 0 = 0
  rw [← adj.homEquiv_naturality_right_symm]
  have hzero : g ≫
      ((sheafSections (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj (op ⊤)).map
        (holExtDeriv X 0) = 0 := by
    ext c
    exact holExtDerivSection_constHolForm X ⊤ c
  rw [hzero]
  apply (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 1)).injective
  simp [Adjunction.homEquiv_unit]

noncomputable def constToHolDeRham {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X.topCat) 0).obj
      ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of ℂ)) ⟶
      holDeRhamComplex X where
  f n :=
    if h : n = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ n h).hom ≫
        constToHolFormZero X ≫ eqToHom (by subst h; rfl)
    else 0
  comm' i j hij := by
    simp only [CochainComplex.singleFunctor, HomologicalComplex.single_obj_d, Limits.zero_comp]
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by
        have h : (0 : ℤ) + 1 = j := hij
        omega
      subst hj
      simp only [↓reduceDIte, Category.assoc]
      change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        constToHolFormZero X ≫ 𝟙 (holFormSheaf X 0) ≫
          (holExtDeriv X 0 ≫ 𝟙 (holFormSheaf X 1)) = 0
      rw [Category.id_comp, Category.comp_id, constToHolFormZero_comp_extDeriv_zero,
        Limits.comp_zero]
    · simp [hi]

abbrev AbSheaf (X : TopCat.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X

instance (priority := 2000) hasSheafifyAbSheaf (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  inferInstance

instance (priority := 2000) hasWeakSheafifyAbSheaf (X : TopCat.{0}) :
    HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  inferInstance

noncomputable instance abelianAbSheaf (X : TopCat.{0}) :
    Abelian (AbSheaf X) :=
  inferInstance

instance (priority := 2000) hasZeroObjectAbSheaf (X : TopCat.{0}) : Limits.HasZeroObject (AbSheaf X) :=
  Abelian.hasZeroObject

noncomputable instance hasDerivedCategoryAbSheaf (X : TopCat.{0}) :
    HasDerivedCategory.{1} (AbSheaf X) :=
  HasDerivedCategory.standard (AbSheaf X)

noncomputable def freeZ (X : TopCat.{0}) (U : Opens X) : AbSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

noncomputable def freeZMap {X : TopCat.{0}} {U V : Opens X} (h : U ≤ V) :
    freeZ X U ⟶ freeZ X V :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
    (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free)

abbrev HypercohomologyOn (X : TopCat.{0}) (U : Opens X)
    (K : CochainComplex (AbSheaf X) ℤ) (k : ℤ) : Type 1 :=
  (DerivedCategory.singleFunctor (AbSheaf X) 0).obj (freeZ X U) ⟶
    (DerivedCategory.Q.obj K)⟦k⟧

abbrev Hypercohomology (X : TopCat.{0}) (K : CochainComplex (AbSheaf X) ℤ) (k : ℤ) : Type 1 :=
  HypercohomologyOn X ⊤ K k

noncomputable def hypercohomologyMap {X : TopCat.{0}} {U : Opens X}
    {K L : CochainComplex (AbSheaf X) ℤ} {k : ℤ} (f : K ⟶ L) :
    HypercohomologyOn X U K k →+ HypercohomologyOn X U L k where
  toFun x := x ≫ (DerivedCategory.Q.map f)⟦k⟧'
  map_zero' := Limits.zero_comp
  map_add' x y := Preadditive.add_comp _ _ _ x y _

noncomputable def hypercohomologyRestrict {X : TopCat.{0}} {U V : Opens X}
    {K : CochainComplex (AbSheaf X) ℤ} {k : ℤ} (h : U ≤ V) :
    HypercohomologyOn X V K k →+ HypercohomologyOn X U K k where
  toFun x := (DerivedCategory.singleFunctor (AbSheaf X) 0).map (freeZMap h) ≫ x
  map_zero' := Limits.comp_zero
  map_add' x y := Preadditive.comp_add _ _ _ _ x y

noncomputable abbrev constSheaf (X : TopCat.{0}) (A : AddCommGrpCat.{0}) : AbSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj A

noncomputable def constRatToComplexComplexMap (X : TopCat.{0}) :
    (CochainComplex.singleFunctor (AbSheaf X) 0).obj (constSheaf X (AddCommGrpCat.of ℚ)) ⟶
      (CochainComplex.singleFunctor (AbSheaf X) 0).obj (constSheaf X (AddCommGrpCat.of ℂ)) :=
  (CochainComplex.singleFunctor (AbSheaf X) 0).map
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (Rat.castHom ℂ).toAddMonoidHom))

private theorem hodgeTruncComm {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (p : ℤ)
    {a b : ℕ} {i j : ℤ}
    (hi : (ComplexShape.embeddingUpIntGE p).f a = i)
    (hj : (ComplexShape.embeddingUpIntGE p).f b = j) :
    (K.stupidTruncXIso _ hi).hom ≫ K.d i j =
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE p)).d i j ≫
        (K.stupidTruncXIso _ hj).hom := by
  subst i j
  let e := ComplexShape.embeddingUpIntGE p
  have hd := (K.restriction e).extend_d_eq e
    (rfl : e.f a = e.f a) (rfl : e.f b = e.f b)
  change _ = ((K.restriction e).extend e).d (e.f a) (e.f b) ≫ _
  have hr : (K.restriction e).d a b = K.d (e.f a) (e.f b) := rfl
  rw [hd, hr]
  simp [HomologicalComplex.stupidTruncXIso, Category.assoc]

noncomputable def hodgeStupidTruncIncl {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasZeroObject C] (K : CochainComplex C ℤ) (p : ℤ) :
    K.stupidTrunc (ComplexShape.embeddingUpIntGE p) ⟶ K where
  f i := if hi : p ≤ i then
    (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE p)
      (i := (i - p).toNat) (by
        change p + ((i - p).toNat : ℤ) = i
        omega)).hom
    else 0
  comm' i j hij := by
    let e := ComplexShape.embeddingUpIntGE p
    by_cases hi : p ≤ i
    · have hj : p ≤ j := by
        change i + 1 = j at hij
        omega
      have hei : e.f (i - p).toNat = i := by
        change p + ((i - p).toNat : ℤ) = i
        omega
      have hej : e.f (j - p).toNat = j := by
        change p + ((j - p).toNat : ℤ) = j
        omega
      rw [dif_pos hi, dif_pos hj]
      exact hodgeTruncComm K p hei hej
    · have hzero : IsZero ((K.stupidTrunc e).X i) :=
        K.isZero_stupidTrunc_X e i (by
          intro t ht
          change p + (t : ℤ) = i at ht
          omega)
      exact hzero.eq_of_src _ _

noncomputable abbrev hodgeConstantComplex (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :=
  (CochainComplex.singleFunctor (AbSheaf X) 0).obj (constSheaf X A)

def IsRationalHodgeClass {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : Hypercohomology X.topCat (hodgeConstantComplex X.topCat (AddCommGrpCat.of ℚ)) (2 * p : ℕ)) :
    Prop :=
  ∃ β : Hypercohomology X.topCat
      ((holDeRhamComplex X).stupidTrunc (ComplexShape.embeddingUpIntGE p)) (2 * p : ℕ),
    hypercohomologyMap (U := ⊤) (hodgeStupidTruncIncl (holDeRhamComplex X) p) β =
      hypercohomologyMap (U := ⊤) (constToHolDeRham X)
        (hypercohomologyMap (U := ⊤) (constRatToComplexComplexMap X.topCat) α)

def OrdinaryHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : Hypercohomology X.topCat (hodgeConstantComplex X.topCat (AddCommGrpCat.of ℚ)) (2 * p : ℕ)),
    IsRationalHodgeClass X p α →
    ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
      Z ⊆ X.carrier ∧
      zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
      hypercohomologyRestrict (le_top : X.complOpen Z hZ ≤ ⊤) α = 0

def wishpool_target_prop : Prop := OrdinaryHodgeConjecture
