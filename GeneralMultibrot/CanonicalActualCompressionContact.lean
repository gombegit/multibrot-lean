/-
Private general-degree Multibrot AL3.0. The actual injective
radial compression fixes an open neighborhood of the entire
compact marked core. Thus every subset of the core has EXACT
unchanged physical contact times, every completed endpoint
tail remains fixed, and simultaneous disjoint path
representatives remain disjoint. The original affine gap
parameters are untouched.
-/
module
public import GeneralMultibrot.CanonicalActualInjectiveCompression
public import GeneralMultibrot.CanonicalActualFixedTailHomotopy

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFixedTailHomotopy
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.CanonicalActualCompressionContact
set_option maxHeartbeats 1900000

def compressedPathHomotopy {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U):C(I×I,ℂ):=
  ⟨fun q=>(D.H (q.1,⟨γ q.2,hγ q.2⟩):ℂ),D.H.continuous.subtype_val.comp
      (continuous_fst.prodMk ((γ.continuous.comp continuous_snd).subtype_mk _))⟩

def compressedPath {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U):C(I,ℂ):=
  ⟨fun t=>compressedPathHomotopy D γ hγ (1,t),
    (compressedPathHomotopy D γ hγ).continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma compression_path_mem {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)(s t:I):compressedPathHomotopy D γ hγ (s,t)∈U:=
  (D.H (s,⟨γ t,hγ t⟩)).2

lemma compression_path_zero {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)(t:I):compressedPathHomotopy D γ hγ (0,t)=γ t:=
  congrArg Subtype.val (D.atZero ⟨γ t,hγ t⟩)

lemma actual_compression_contact_iff {U K O T:Set ℂ}(D:InjectiveDiskCompression U K O)
    (hT:T⊆K)(γ:C(I,ℂ))(hγ:∀t,γ t∈U)(s t:I):
    compressedPathHomotopy D γ hγ (s,t)∈T↔γ t∈T:=by
  by_cases h:γ t∈K
  · have he:=congrArg Subtype.val (D.eqOn s ⟨γ t,hγ t⟩ (D.coversK h))
    change compressedPathHomotopy D γ hγ (s,t)=γ t at he
    rw [he]
  · have hN:compressedPathHomotopy D γ hγ (s,t)∉K:=D.preserve s ⟨γ t,hγ t⟩ h
    exact iff_of_false (fun h=>hN (hT h)) (fun hh=>h (hT hh))

lemma actual_compression_contact_preimage {U K O T:Set ℂ}(D:InjectiveDiskCompression U K O)
    (hT:T⊆K)(γ:C(I,ℂ))(hγ:∀t,γ t∈U):
    compressedPath D γ hγ ⁻¹'T=γ ⁻¹'T:=by
  ext t
  exact actual_compression_contact_iff D hT γ hγ 1 t

lemma actual_compression_affine_gap {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)(st:I×I):
    literalGap (compressedPath D γ hγ) st=
      compressedPath D (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t)):=by
  ext t;rfl

/-- Complete physical endpoint tails are fixed UNIFORMLY in
homotopy parameter, since the whole true compact core lies in
one fixed open neighborhood. -/
theorem actual_compression_fixed_tails {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)(h0:γ 0∈K)(h1:γ 1∈K):
    ∃δ>0,∀s t:I,((t:ℝ)<δ∨1-δ<(t:ℝ))→
      compressedPathHomotopy D γ hγ (s,t)=γ t:=by
  have hN₀:γ ⁻¹'D.fixed∈𝓝 (0:I):=γ.continuous.continuousAt.preimage_mem_nhds
    (D.fixedOpen.mem_nhds (D.coversK h0))
  have hN₁:γ ⁻¹'D.fixed∈𝓝 (1:I):=γ.continuous.continuousAt.preimage_mem_nhds
    (D.fixedOpen.mem_nhds (D.coversK h1))
  obtain ⟨ε,hε,hεB⟩:=Metric.mem_nhds_iff.mp hN₀
  obtain ⟨η,hη,hηB⟩:=Metric.mem_nhds_iff.mp hN₁
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro s t ht
  have hFix:γ t∈D.fixed:=by
    rcases ht with ht|ht
    · apply hεB
      change dist (t:ℝ) 0<ε
      rw [Real.dist_eq,sub_zero,abs_of_nonneg t.2.1]
      exact ht.trans_le (min_le_left _ _)
    · apply hηB
      change dist (t:ℝ) 1<η
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.2.2)]
      have h:=min_le_right ε η
      linarith
  exact congrArg Subtype.val (D.eqOn s ⟨γ t,hγ t⟩ hFix)

/-- Postcomposition by any actual continuous map on the
source disk keeps the completed homotopy fixed near both
ends. The source contact census remains exact. -/
theorem actual_compression_mapped_homotopy {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈U)(h0:γ 0∈K)(h1:γ 1∈K)
    {G:ℂ→ℂ}(hG:ContinuousOn G U):
    ∃H:C(I×I,ℂ),
      (∀s t,H (s,t)=G (compressedPathHomotopy D γ hγ (s,t)))∧
      (∀t,H (0,t)=G (γ t))∧
      (∀t,H (1,t)=G (compressedPath D γ hγ t))∧
      ∃δ>0,∀s t:I,((t:ℝ)<δ∨1-δ<(t:ℝ))→H (s,t)=H (0,t):=by
  let E:=compressedPathHomotopy D γ hγ
  let H:C(I×I,ℂ):=⟨G∘E,hG.comp_continuous E.continuous (fun q=>compression_path_mem D γ hγ q.1 q.2)⟩
  obtain ⟨δ,hδ,hFix⟩:=actual_compression_fixed_tails D γ hγ h0 h1
  exact ⟨H,fun _ _=>rfl,fun t=>congrArg G (compression_path_zero D γ hγ t),
    fun _=>rfl,δ,hδ,fun s t ht=>congrArg G ((hFix s t ht).trans (compression_path_zero D γ hγ t).symm)⟩

/-- Genuine simultaneous disjoint physical horizontal
representatives remain disjoint under the actual common
compression (including their marked completed endpoints). -/
theorem actual_compressed_disjoint_representatives {U K O:Set ℂ}(D:InjectiveDiskCompression U K O)
    (γ δ:C(I,ℂ))(hγ:∀t,γ t∈U)(hδ:∀t,δ t∈U)
    (hDisj:Disjoint (range γ) (range δ)):
    Disjoint (range (compressedPath D γ hγ)) (range (compressedPath D δ hδ)):=by
  rw [disjoint_left]
  rintro z ⟨s,hs⟩ ⟨t,ht⟩
  have he: D.H (1,⟨γ s,hγ s⟩)=D.H (1,⟨δ t,hδ t⟩):=
    Subtype.ext (hs.trans ht.symm)
  have hg:=congrArg Subtype.val (D.inj 1 he)
  exact disjoint_left.mp hDisj (mem_range_self s) ⟨t,hg.symm⟩

end GeneralMultibrot.CanonicalActualCompressionContact
