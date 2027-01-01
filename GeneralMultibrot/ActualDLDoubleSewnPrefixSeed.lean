/-
The earlier doubly-sewn source immersion for literal lagged DL
vertical leaves: inclusion ι of the first lagged source composed
with the genuine second sewn projection C.Q. The original selected
rectangle q is unchanged. One common embedded source collar is
derived from the physical common cap, so every prefix starts on its
specified mark, not an independently chosen sheet.
Source recovery, kernel check pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnEmbedding
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualDLInitialCollar
public import GeneralMultibrot.ActualDLTruncatedPrefixFamilies
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
set_option autoImplicit false
set_option maxHeartbeats 2800000

structure PrefixSeed {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (C:FilledEnd Z (R.H ''B)) where
  maps:MapsTo C.Q C.D R.D
  L:MarkedInitialLift r q (I.G∘C.Q) C.D
  O:Set ℂ
  openO:IsOpen O
  subO:O⊆C.D
  injO:InjOn (I.G∘C.Q) O
  capO:C.H ''(R.H ''B₀)⊆O
  cap:∀x∈B₀,(I.G∘C.Q) (C.H (R.H x))=T.H x
  lowEq:L.L=Bx r∩q⁻¹'((I.G∘C.Q) ''O)
  seed:L.seed=(invFunOn (I.G∘C.Q) O)∘q

theorem actual_double_sewn_prefix_seed {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (C:FilledEnd Z (R.H ''B))(hBK:B⊆K)(hB₀:B₀⊆B∩K')
    (hZ:Z⊆R.D)(qd:DifferentiableOn ℂ q (Bx r)):
    Nonempty (PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C):=by
  have hCap:R.H ''B⊆R.D:=(image_mono (hBK.trans R.KV)).trans R.HV
  have hQ:MapsTo C.Q C.D R.D:=by
    intro z hz
    by_cases hc:z∈C.C
    · exact hCap (C.Qcap.mapsTo hc)
    · exact hZ (C.exterior ⟨hz,hc⟩)
  have hFd:DifferentiableOn ℂ (I.G∘C.Q) C.D:=I.diff.comp C.Qdiff hQ
  have hFn:∀z∈C.D,deriv (I.G∘C.Q) z≠0:=by
    intro z hz
    rw [((I.diff.differentiableAt (R.Dopen.mem_nhds (hQ hz))).hasDerivAt.comp z
      (C.Qdiff.differentiableAt (C.Dopen.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (I.regular _ (hQ hz)) (C.Qregular _ hz)
  let S₀:=C.V∩(R.H ''I.O)
  let O:=C.H ''S₀
  have hSO:IsOpen S₀:=C.Vjordan.isOpen.inter (R.H.isOpenMap _ I.openO)
  have hO:IsOpen O:=C.H.isOpenMap _ hSO
  have hOD:O⊆C.D:=(image_mono inter_subset_left).trans C.HV
  have hI:InjOn (I.G∘C.Q) O:=by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    have he':I.G u=I.G v:=by
      change I.G (C.Q (C.H u))=I.G (C.Q (C.H v)) at he
      rwa [show C.Q (C.H u)=u from C.QH hu.1,show C.Q (C.H v)=v from C.QH hv.1] at he
    obtain ⟨a,ha,rfl⟩:=hu.2
    obtain ⟨b,hb,rfl⟩:=hv.2
    rw [I.phys a ha,I.phys b hb] at he'
    rw [T.H.injective he']
  have hCapO:C.H ''(R.H ''B₀)⊆O:=by
    apply image_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨C.KV (mem_image_of_mem _ (hB₀ hx).1),mem_image_of_mem _ (I.KO (hB₀ hx).2)⟩
  have hCapEq:∀x∈B₀,(I.G∘C.Q) (C.H (R.H x))=T.H x:=by
    intro x hx
    change I.G (C.Q (C.H (R.H x)))=T.H x
    rw [show C.Q (C.H (R.H x))=R.H x from C.QH (C.KV (mem_image_of_mem _ (hB₀ hx).1)),
      I.phys x (I.KO (hB₀ hx).2)]
  obtain ⟨L,hL,hSeed⟩:=actual_marked_initial_lift_from_collar C.Dopen qd hFd hFn hO hOD hI
  exact ⟨⟨hQ,L,O,hO,hOD,hI,hCapO,hCapEq,hL,hSeed⟩⟩

/-- Each selected original positive-time prefix is charged either
as actual earlier compact escape or as its own actual complete
source prefix, with the precise lower mark and same literal
q,x,s. No new independent rectangle or initial leaf. -/
theorem actual_double_sewn_prefix_partition {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (C:FilledEnd Z (R.H ''B))(A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C)
    {x s:ℝ}(hx:x∈Ioo 0 r)(hs:s∈Ioo 0 1){p:ℂ}(hp:p∈B₀)
    (hLow:∃ε>0,∃t∈Ioo (0:ℝ) 1,∀x'∈ball x ε,∀u∈Ioc 0 t,linePt x' u∈A.L.L)
    (hStart:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (T.H p))):
    Nonempty (TruncatedPrefixLift A.L hx hs (C.H (R.H p))):=by
  have hP:C.H (R.H p)∈A.O:=A.capO (mem_image_of_mem _ (mem_image_of_mem _ hp))
  have hStart':Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 ((I.G∘C.Q) (C.H (R.H p)))):=by
    rwa [A.cap p hp]
  exact actual_truncated_marked_prefix_lift A.L A.openO A.subO A.injO A.seed hP hx hs hLow hStart' 

end GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
