/- Recovery reconstruction: actual canonical target radial inverse
on the regular upper thin frame, with complete marked upper ends.
The positive trim is the previously chosen physical trim, not a
new independent homeomorphism. -/
module
public import GeneralMultibrot.ActualALSewnUpperMarkedEnds
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALSewnUpperDeckIslands
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALUpperProperSegments GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
namespace GeneralMultibrot.ActualALSewnUpperFrameAtlas
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R){w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)
variable (E:trimmed H L (fun _=>0)≃ₜtrimmed H L a)
variable (hZ:trimmed H L (fun _=>0)=Z)(hY:trimmed H L a⊆target R)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u

def qFrame:upper u (trimmed H L a)→Z:=
  Homeomorph.setCongr hZ∘E.symm∘projectionThin u (trimmed H L a) hY

include D in
theorem actual_qFrame_cover:IsCoveringMap (qFrame u H L a E hZ hY)∧
    IsProperMap (qFrame u H L a E hZ hY):=by
  let C:=actual_projectionThin_cover D u (trimmed H L a) hY
  exact ⟨(C.1.homeomorph_comp E.symm).homeomorph_comp (Homeomorph.setCongr hZ),
    (Homeomorph.setCongr hZ).isProperMap.comp (E.symm.isProperMap.comp C.2)⟩

theorem actual_qFrame_old_coordinate(x:upper u (trimmed H L a)):
    (qFrame u H L a E hZ hY x:ℂ)=(E.symm (projectionThin u (trimmed H L a) hY x):ℂ):=rfl

theorem actual_qFrame_physical_push(x:upper u (trimmed H L a)):
    (E ((Homeomorph.setCongr hZ).symm (qFrame u H L a E hZ hY x)):ℂ)=(π x.val).val:=by
  change (E ((Homeomorph.setCongr hZ).symm ((Homeomorph.setCongr hZ)
    (E.symm (projectionThin u (trimmed H L a) hY x)))):ℂ)=_
  rw[Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]
  rfl

theorem actual_radial_push_maps (ha:∀i,0≤a i∧a i<L.k i/2):
    ∀i,MapsTo (radialPush (a i) (L.k i/2)) (Ioo 0 (L.k i)) (Ioo (a i) (L.k i)):=by
  intro i s hs
  let r:=L.k i/2
  have hr:0<r:=half_pos (L.pos i)
  have hA:a i<r:=(ha i).2
  rcases le_or_gt s r with hle|hgt
  · rw[radialPush_low hr hle]
    have hp:0<(r-a i)/r:=div_pos (sub_pos.2 hA) hr
    have hm:=mul_le_mul_of_nonneg_left hle hp.le
    rw[div_mul_cancel₀ _ hr.ne'] at hm
    exact ⟨by linarith[mul_pos hp hs.1],by dsimp[r] at *;linarith[L.pos i]⟩
  · rw[radialPush_high hr hgt.le]
    exact ⟨hA.trans hgt,hs.2⟩

theorem actual_qFrame_near
    (ha:∀i,0≤a i∧a i<L.k i/2)
    (hSmall:∀i,Lsmall.k i≤L.k i/2)
    (hBig:∀i,Q.big i=(a (some (phase i))+L.k (some (phase i)))/2)
    (hPr:∀i (z:Strip (Q.big i)),(Q.pr i z:ℂ)=P (some (phase i)) z.val)
    (hEf:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun i=>radialPush (a i) (L.k i/2)) x):
    ∀i x,qFrame u H L a E hZ hY x∈O H Lsmall (some (phase i))→
      x.val∈islandRegion Q π i:=by
  intro i x hx
  obtain ⟨z,hz,hEq⟩:=hx
  let j:=some (phase i)
  let r:=L.k j/2
  let z':=radialLift (radialPush (a j) r) z
  have hr:0<r:=half_pos (L.pos j)
  have hzR:z.im<r:=hz.2.trans_le (hSmall j)
  have hzL:z∈S (L.k j):=S_mono ((hSmall j).trans (half_le_self (L.pos j).le)) hz
  have hPos:0<(r-a j)/r:=div_pos (sub_pos.2 (ha j).2) hr
  have hzIm:z'.im=a j+(r-a j)/r*z.im:=by
    rw[show z'.im=radialPush (a j) r z.im from radialLift_im _ _,radialPush_low hr hzR.le]
  have hm:=mul_lt_mul_of_pos_left hzR hPos
  rw[div_mul_cancel₀ _ hr.ne'] at hm
  have hz' : z'∈S (Q.big i):=by
    have hb:Q.big i=(a j+L.k j)/2:=hBig i
    refine ⟨?_,?_⟩
    · rw[hzIm];linarith[mul_pos hPos hz.1,(ha j).1]
    · rw[hzIm,hb];dsimp[r] at *;linarith[(ha j).1]
  let x₀:trimmed H L (fun _=>0):=(Homeomorph.setCongr hZ).symm (qFrame u H L a E hZ hY x)
  have hE0:(E x₀:ℂ)=P j z':=by
    rw[hEf]
    exact radialMap_eq H L (fun _=>le_rfl) (fun i=>(ha i).1) (actual_radial_push_maps H L a ha) hzL hEq
  have hPx:Q.pr i ⟨z',hz'⟩=π x.val:=Subtype.ext (by
    rw[hPr,←hE0]
    exact actual_qFrame_physical_push u H L a E hZ hY x)
  change π x.val ∈ Q.large i
  rw [←hPx]
  exact Q.prMaps i ⟨z',hz'⟩

/-- The true upper marked ends use the already chosen physical
target trim and the same actual frame. -/
def qFrameEnds
    (hLow:∀i x,qFrame u H L a E hZ hY x∈O H Lsmall (some (phase i))→
      x.val∈islandRegion Q π i):
    MarkedEnds (upper u (trimmed H L a)) (Isl Q π):=
  markedEnds Q π (projection_cover D.cover u) Subtype.val continuous_subtype_val H Lsmall
    (qFrame u H L a E hZ hY) (actual_qFrame_cover D u H L a E hZ hY).2 hLow

end GeneralMultibrot.ActualALSewnUpperFrameAtlas
