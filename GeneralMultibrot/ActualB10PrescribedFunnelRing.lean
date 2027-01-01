/- Exact physical Sys low funnel is a genuine ring with the
ORIGINAL peripheral strip and the literal cutoff height.
No new angular marking is selected. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
public import GeneralMultibrot.AnnularCollarCover
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2500000

theorem actual_prescribed_physical_funnel_ring {K Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h y:ℝ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hy:0<y)(hyh:y≤h)(hDo:IsOpen D)
    (hIm:P '' S y=D\K)
    (hFib:∀z∈S y,∀w∈S y,P z=P w→∃n:ℤ,w=z+n):
    ∃ R:RingCoordinates D K,R.h=y∧R.P=P∧R.theta=θ:=by
  let V:=fun z:ℂ=>P (I*z)
  have Vd:DifferentiableOn ℂ V (verticalStrip y):=
    U.af.diff.comp (by fun_prop) (fun z hz=>S_mono hyh (rotate_to_horizontal hz))
  have Vm:MapsTo V (verticalStrip y) (D\K):=fun z hz=>hIm ▸ mem_image_of_mem P (rotate_to_horizontal hz)
  have Vder:∀z∈verticalStrip y,deriv V z≠0:=by
    intro z hz
    have H:HasDerivAt (fun z:ℂ=>I*z) I z:=by simpa using (hasDerivAt_id z).const_mul I
    have hA:HasDerivAt P (deriv P (I*z)) (I*z):=
      (U.af.diff.differentiableAt ((isOpen_S h).mem_nhds (S_mono hyh (rotate_to_horizontal hz)))).hasDerivAt
    change deriv (P∘fun u:ℂ=>I*u) z≠0
    rw[(hA.comp z H).deriv]
    exact mul_ne_zero (U.af.deriv_ne _ (S_mono hyh (rotate_to_horizontal hz))) I_ne_zero
  have Vp:∀z∈verticalStrip y,V (z+I)=V z:=by
    intro z hz
    change P (I*(z+I))=P (I*z)
    rw[show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    exact U.af.per (S_mono hyh (rotate_to_horizontal hz)) (-1)
  have Vf:∀z∈verticalStrip y,∀w∈verticalStrip y,V z=V w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn+(w-z)*I_sq
  have VIm:V '' verticalStrip y=D\K:=by
    apply subset_antisymm (image_subset_iff.2 Vm)
    intro z hz
    obtain ⟨u,hu,rfl⟩:=hIm.symm ▸ hz
    refine ⟨-I*u,rotate_to_vertical hu,?_⟩
    dsimp[V]
    rw[show I*(-I*u)=u by linear_combination (-u)*I_sq]
  have CovV:AnnularStripCover y (D\K) V:=VIm ▸ strip_cover_of_periodic_holo hy Vd Vder Vp Vf
  let rot:S y≃ₜverticalStrip y:=
    ⟨⟨(fun z=>⟨-I*(z:ℂ),rotate_to_vertical z.2⟩),(fun z=>⟨I*(z:ℂ),rotate_to_horizontal z.2⟩),
      fun z=>Subtype.ext (by change I*(-I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq),
      fun z=>Subtype.ext (by change -I*(I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq)⟩,
      ((continuous_const.mul continuous_subtype_val).subtype_mk _),
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  have hPm:MapsTo P (S y) (D\K):=fun z hz=>hIm ▸ mem_image_of_mem P hz
  have hEq:hPm.restrict=CovV.maps.restrict∘rot:=by
    funext z
    apply Subtype.ext
    change P z=P (I*(-I*(z:ℂ)))
    congr 1
    linear_combination (z:ℂ)*I_sq
  have hCov:IsCoveringMap hPm.restrict:=by rw[hEq];exact CovV.cover.comp_homeomorph rot
  have hPd:DifferentiableOn ℂ P (S y):=U.af.diff.mono (S_mono hyh)
  have hCV:Cov P (S y) (D\K):=⟨isOpen_S _,hPd,
    IsCoveringMapOn.of_isCoveringMap_subtype (hDo.sdiff hK.isClosed) (fun z=>hPm z.2) hCov⟩
  have hPs:∀w∈D\K,∃z∈S y,P z=w:=by
    intro w hw
    have H:w∈P '' S y:=hIm.symm ▸ hw
    exact H
  have hAF:AF (D\K) (𝓝ˢ K) P y:=⟨hy,hPd,hPm,
    fun z hz=>U.af.deriv_ne _ (S_mono hyh hz),fun z hz=>U.af.period _ (S_mono hyh hz),
    hPs,fun T hTo hTc f hfd hfm z hz a ha he=>hCV.lift hTo hTc hfd hfm hz ha he,
    fun O hO=>by
      obtain ⟨δ,hδ,hU⟩:=U.af.low O hO
      exact ⟨δ,hδ,fun z hz hi=>hU _ (S_mono hyh hz) hi⟩,
    ⟨1,one_pos,fun z hz w hw _ _ he=>hFib z hz w hw he⟩⟩
  have hOnto:∀t>0,∃O∈𝓝ˢ K,O∩(D\K)⊆P '' S (min t y):=by
    intro t ht
    obtain ⟨O,hO,hOsub⟩:=U.onto (min t y) (lt_min ht hy)
    refine ⟨O,hO,?_⟩
    intro z hz
    have hzY:z∈Y:=by
      obtain ⟨u,hu,he⟩:=hPs z hz.2
      rw[←he]
      exact U.af.maps (S_mono hyh hu)
    exact image_mono (S_mono (min_le_left _ _)) (hOsub ⟨hz.1,hzY⟩)
  obtain ⟨l,ld,le,lp⟩:=U.log_mark
  exact ⟨⟨φ,θ,P,y,E,⟨hAF,hOnto,⟨l,ld.mono (S_mono hyh),
    fun z hz=>le z (S_mono hyh hz),fun z hz=>lp z (S_mono hyh hz)⟩⟩,hFib⟩,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualB10BoundedPathClass
