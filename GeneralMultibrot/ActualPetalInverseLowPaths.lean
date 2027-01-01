/- True local return calibration controls arbitrary actual approaches to
both compact child holes. An enlarged critical inverse hole is allowed.
Low strip height is derived from exact coverage and the physical small
hole, not from the abstract degree relation for the strip transition. -/
module
public import GeneralMultibrot.ActualPetalLocalInverseIdentity
public import GeneralMultibrot.ActualEnlargedRingToBasedMarkSmallLow
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
universe uPath
set_option maxHeartbeats 2600000

/-- Every sufficiently LOW lift of a point in the actual local target
collar has a preimage under the same degree-one marked coordinate.
The outer universal cover may have other sheets away from the low end. -/
theorem actual_target_mark_low_lifts {Y V Z:Set ℂ}{Q:ℂ→ℂ}{k:ℝ}
    (E:AF Y (𝓝ˢ Z) Q k)(A:RingCoordinates V Z)
    {R:ℂ→ℂ}(hRm:MapsTo R (S A.h) (S k))
    (hRe:∀z∈S A.h,Q (R z)=A.P z)
    (hRp:∀z∈S A.h,R (z+1)=R z+1)
    (hRLow:∀ε>0,∃η>0,∀z∈S A.h,z.im<η→(R z).im<ε):
    ∃δ>0,∃O∈𝓝ˢ Z,∀z∈S k,z.im<δ→Q z∈O→Q z∈V\Z→∃w∈S A.h,R w=z:=by
  obtain ⟨δ,hδ,hInj⟩:=E.inj
  obtain ⟨η,hη,hLow⟩:=hRLow δ hδ
  obtain ⟨O,hO,hOnto⟩:=A.chart.onto η hη
  refine ⟨δ,hδ,O,hO,?_⟩
  intro z hz hzδ hQO hQz
  obtain ⟨w,hw,he⟩:=hOnto ⟨hQO,hQz⟩
  have hwS:w∈S A.h:=S_mono (min_le_right _ _) hw
  obtain ⟨n,hn⟩:=hInj _ (hRm hwS) _ hz (hLow _ hwS (hw.2.trans_le (min_le_left _ _))) hzδ ((hRe _ hwS).trans he)
  exact ⟨w+n,add_mem hwS n,(actual_nested_lift_period_int hRp w hwS n).trans hn.symm⟩

/-- If the target physical path approaches the genuine target hole,
and its selected inverse approaches the genuine source hole, then this
very selected inverse on the based global strip is low. The local
annular factorization is what prevents a wrong end-lift choice. -/
theorem actual_petal_inverse_low_paths {Y U K V Z C:Set ℂ}
    {p P Q:ℂ→ℂ}{h k:ℝ}(E:AF Y (𝓝ˢ Z) Q k)
    (L:ActualLiftedEnd p P h)(N:ActualLiftedEnd p Q k)
    (A₀:RingCoordinates U K)(A₁:RingCoordinates V Z)
    {f:ℂ→ℂ}{e:ℕ}(F:ActualWaveReturnCover A₀ A₁ f e)
    (hV:IsOpen V)(hZV:Z⊆V)(hY:Disjoint Y Z)
    {G R T:ℂ→ℂ}(hRm:MapsTo R (S A₁.h) (S k))
    (hRe:∀z∈S A₁.h,Q (R z)=A₁.P z)(hRp:∀z∈S A₁.h,R (z+1)=R z+1)
    (hRLow:∀ε>0,∃η>0,∀z∈S A₁.h,z.im<η→(R z).im<ε)
    (hTm:MapsTo T (S A₀.h) (S h))
    (hEq:∀z∈S A₀.h,G (N.T' (R (F.F z)))=L.T' (T z))
    (hLow:∀{ι:Type uPath}{l:Filter ι}{u:ι→ℂ},(∀ᶠ i in l,u i∈S A₀.h)→
      (∀O∈𝓝ˢ C,∀ᶠ i in l,P (T (u i))∈O)→∀ε>0,∀ᶠ i in l,(T (u i)).im<ε)
    {ι:Type uPath}{l:Filter ι}{u:ι→ℂ}(hu:∀ᶠ i in l,u i∈S k)
    (huLow:∀ε>0,∀ᶠ i in l,(u i).im<ε)
    (hTarget:∀O∈𝓝ˢ Z,∀ᶠ i in l,Q (u i)∈O)
    (hSource:∀O∈𝓝ˢ C,∀ᶠ i in l,p (G (N.T' (u i)))∈O):
    ∀ε>0,∀ᶠ i in l,(L.T (G (N.T' (u i)))).im<ε:=by
  classical
  obtain ⟨δ,hδ,O,hO,hCoverLow⟩:=actual_target_mark_low_lifts E A₁ hRm hRe hRp hRLow
  have hCover:∀ᶠ i in l,∃w∈S A₀.h,R (F.F w)=u i:=by
    filter_upwards[hu,huLow δ hδ,hTarget O hO,hTarget V (hV.mem_nhdsSet.2 hZV)] with i hi hiLow hiO hV'
    have hZ':Q (u i)∉Z:=fun hZ'=>disjoint_left.1 hY (E.maps hi) hZ'
    obtain ⟨w,hw,hW⟩:=hCoverLow _ hi hiLow hiO ⟨hV',hZ'⟩
    exact ⟨F.R w,F.Rm hw,by rw[F.FR _ hw,hW]⟩
  let v:ι→ℂ:=fun i=>if h:∃w∈S A₀.h,R (F.F w)=u i then Classical.choose h else 0
  have hV':∀ᶠ i in l,v i∈S A₀.h∧R (F.F (v i))=u i:=by
    filter_upwards[hCover] with i hi
    simpa only[v,dif_pos hi] using Classical.choose_spec hi
  have hPin:∀ᶠ i in l,L.T' (T (v i))=G (N.T' (u i)):=by
    filter_upwards[hV'] with i hi
    have H:=hEq _ hi.1
    rw[hi.2] at H
    exact H.symm
  have hProj:∀O∈𝓝ˢ C,∀ᶠ i in l,P (T (v i))∈O:=by
    intro O hO
    filter_upwards[hV',hPin,hSource O hO] with i hi hP hO'
    rw[←L.right _ (hTm hi.1),L.proj _ (L.maps' (hTm hi.1)),hP]
    exact hO'
  intro ε hε
  have hL:=hLow (hV'.mono (fun i hi=>hi.1)) hProj ε hε
  filter_upwards[hV',hPin,hL] with i hi hP hLi
  rwa[hP.symm,L.right _ (hTm hi.1)]

end GeneralMultibrot.ActualNormalizedFilledEnd
