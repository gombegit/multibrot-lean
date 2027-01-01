/- Recovery reconstruction: the actual radial inverse upper chart
maps an arbitrarily small canonical inner strip to a true physical
annular band of normalized height below 1/4. The mark and the
positive contour height are the same ones as in the selected trim. -/
module
public import GeneralMultibrot.ActualALSewnTinyRingTails
public import GeneralMultibrot.ActualALSewnUpperOuterSafety
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperRim GeneralMultibrot.ActualALSewnOuterArch
open GeneralMultibrot.ActualALSewnTinyRingTails GeneralMultibrot.ActualALSewnUpperFrameAtlas
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnActualTinyPoint
set_option maxHeartbeats 3500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)
variable (E:trimmed H L (fun _=>0)≃ₜtrimmed H L a)
variable (hZ:trimmed H L (fun _=>0)=Z)(hY:trimmed H L a⊆target R)
variable (hFin:∀x:target R,((GeneralMultibrot.PrimitiveActualGaloisFactor.projection u)⁻¹'{x}).Finite)
variable [Finite (Isl Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u))]

theorem actual_qFrame_tiny_point
    (ha:∀i,0<a i∧a i<L.k i/2)
    (hSmall:∀i,Lsmall.k i≤L.k i/2)
    (hRad:∀i,Q.r i=a (some (phase i)))
    (hTiny:∀i,Lsmall.k (some (phase i))≤delta Q i/4)
    (hBig:∀i,Q.big i=(a (some (phase i))+L.k (some (phase i)))/2)
    (hPr:∀i (z:Strip (Q.big i)),(Q.pr i z:ℂ)=P (some (phase i)) z.val)
    (hEf:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun i=>radialPush (a i) (L.k i/2)) x)
    (i:ZMod p)(x:upper u (trimmed H L a))
    (hx:qFrame u H L a E hZ hY x∈O H Lsmall (some (phase i))):
    ∃I:AllRing Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u),x.val∈lowBand Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (projection_cover D.cover u) hFin I:=by
  have hIsland:=actual_qFrame_near D Q u H L Lsmall a E hZ hY
    (fun i=>⟨(ha i).1.le,(ha i).2⟩) hSmall hBig hPr hEf i x hx
  obtain ⟨I,hI,hIX⟩:=actual_island_component_at Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) i x.val hIsland
  subst i
  obtain ⟨z,hz,hEq⟩:=hx
  let j:=some (phase I.1)
  let r:=L.k j/2
  let z':=radialLift (radialPush (a j) r) z
  have hr:0<r:=half_pos (L.pos j)
  have hzR:z.im<r:=hz.2.trans_le (hSmall j)
  have hzL:z∈S (L.k j):=S_mono ((hSmall j).trans (half_le_self (L.pos j).le)) hz
  have hPos:0<(r-a j)/r:=div_pos (sub_pos.2 (ha j).2) hr
  have hOne:(r-a j)/r≤1:=(div_le_iff₀ hr).2 (by linarith[(ha j).1])
  have hzIm:z'.im=a j+(r-a j)/r*z.im:=by
    rw[show z'.im=radialPush (a j) r z.im from radialLift_im _ _,radialPush_low hr hzR.le]
  have hLower:a j<z'.im:=by rw[hzIm];linarith[mul_pos hPos hz.1]
  have hUpper:z'.im<a j+delta Q I.1/4:=by
    rw[hzIm]
    have hm:=mul_le_of_le_one_left hz.1.le hOne
    have hz'':z.im<delta Q I.1/4:=hz.2.trans_le (hTiny I.1)
    linarith
  have hStrip:z'∈S (Q.big I.1):=by
    refine ⟨(ha j).1.trans hLower,?_⟩
    have hδ:=delta_bounds Q I.1
    have hδb:Q.r I.1+delta Q I.1<Q.big I.1:=hδ.2.2
    rw[←hRad I.1] at hUpper
    linarith[hδ.1,hδb]
  let x₀:trimmed H L (fun _=>0):=(Homeomorph.setCongr hZ).symm (qFrame u H L a E hZ hY x)
  have hE0:(E x₀:ℂ)=P j z':=by
    rw[hEf]
    exact radialMap_eq H L (fun _=>le_rfl) (fun i=>(ha i).1.le)
      (actual_radial_push_maps H L a (fun i=>⟨(ha i).1.le,(ha i).2⟩)) hzL hEq
  have hPx:(GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) x.val=Q.pr I.1 ⟨z',hStrip⟩:=Subtype.ext (by
    rw[hPr,←hE0]
    exact (actual_qFrame_physical_push u H L a E hZ hY x).symm)
  let s:ℝ:=(z'.im-Q.r I.1)/delta Q I.1
  have hd:0<delta Q I.1:=(delta_bounds Q I.1).1
  have hs:0<s∧s<1/4:=by
    rw[←hRad I.1] at hLower hUpper
    exact ⟨div_pos (sub_pos.2 hLower) hd,(div_lt_iff₀ hd).2 (by linarith)⟩
  have hEqZ:z'.im=Q.r I.1+delta Q I.1*s:=by dsimp[s];field_simp [hd.ne'] <;> ring
  obtain ⟨J,v,hJ⟩:=actual_ring_height_exhaust Q (GeneralMultibrot.PrimitiveActualGaloisFactor.projection u) (projection_cover D.cover u) hFin I hIX
    ⟨z',hStrip⟩ hPx s ⟨by linarith[hs.1],by linarith[hs.2]⟩ hEqZ
  exact ⟨⟨I,J⟩,(v,s),⟨trivial,hs⟩,hJ.symm⟩
end GeneralMultibrot.ActualALSewnActualTinyPoint
