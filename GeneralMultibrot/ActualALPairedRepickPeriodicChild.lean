/- A lower-side re-pick retains the same true child-cycle
petal, not only the same coarse union. The critical wrap
uses literal periodic phase equality; ordinary phases are
the phases of the actual proper paths from the same coarse
cover. This provides the exact periodic phase invariant
for the next crossing-count reduction.
Recovered source pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALPeriodicPetalSide
public import GeneralMultibrot.ActualALPhysicalPairedRepick
public import GeneralMultibrot.ActualALPeriodicRankStage
public import GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3600000

theorem actual_AL_repick_preserves_periodic_child {d p q t:ℕ}(hd:2≤d)(hq:2≤q)(hp:0<p)
    (ht:t<p*q){c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)(hP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (i:Fin p)(hDis:Pairwise (Disjoint on actualFlower L))(hKF:actualFlower L i⊆filledJuliaSet d c)
    {Y:Set ℂ}(hY:Y⊆(actualFlower L i)ᶜ)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair (actualFlower L i) φ θ)
    (R:ReflectedOrdinaryEnd θ P h)(F:AF Y (𝓝ˢ (actualFlower L i)) P h)
    {x x' z:ℂ}(γ:Path x z)(η:Path x' z)
    (hx:x∈(criticalIter d c)^[t] '' littleFill L)(hxC:x∈actualFlower L i)
    (hx'C:x'∈actualFlower L i)
    (hxNo:x≠(criticalIter d c)^[i.val] y)(hx'No:x'≠(criticalIter d c)^[i.val] y)
    (hz:z∉actualFlower L i)
    (α β:ProperIdealPath h 0 h univ univ)
    (hγ:∀v∈Ioo (0:I) 1,γ v=P (α.path v))
    (hη:∀v∈Ioo (0:I) 1,η v=P (β.path v))
    {l u:ℝ}(hFree:Disjoint (actualRealRayMarks hd c {(criticalIter d c)^[i.val] y} R) (Ioo l u))
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u):
    x'∈(criticalIter d c)^[t] '' littleFill L:=by
  let f:=criticalIter d c
  let v:=if t=0 then p*q else t
  have hv:0<v:=by dsimp[v];split_ifs;positivity;omega
  have hv':v≤p*q:=by dsimp[v];split_ifs <;> omega
  let i':Fin p:=⟨(v-1)%p,Nat.mod_lt _ hp⟩
  let k:Fin q:=⟨(v-1)/p,by
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.mul_comm q p]
    omega⟩
  have htEq:k.val*p+i'.val+1=v:=by
    change ((v-1)/p)*p+(v-1)%p+1=v
    have h:=Nat.mod_add_div (v-1) p
    rw [Nat.mul_comm p ((v-1)/p)] at h
    omega
  have hPet:f^[t] '' littleFill L=f^[v] '' littleFill L:=by
    by_cases h:t=0
    · subst t
      rw [show v=p*q by simp[v]]
      simpa only [Nat.mod_self] using (actual_little_phase_image_mod hd L G.Ueq G.Vconn G.Vbounded G.zero (p*q)).symm
    · rw [show v=t by simp[v,h]]
  have hx':x∈f^[k.val*p+i'.val+1] '' littleFill L:=by rwa [htEq,←hPet]
  have hxI:x∈actualFlower L i':=mem_iUnion.2 ⟨k,hx'⟩
  have hi:i'=i:=by
    by_contra he
    exact disjoint_left.1 (hDis he) hxI hxC
  have htEq':k.val*p+i.val+1=v:=hi ▸ htEq
  have hx'':x∈f^[k.val*p+i.val+1] '' littleFill L:=hi ▸ hx'
  have hγOut:∀s∈Ioc (0:ℝ) 1,γ.extend s∈(actualFlower L i)ᶜ:=by
    intro s hs
    rw [Path.extend_apply _ ⟨hs.1.le,hs.2⟩]
    by_cases he:s=1
    · subst s;simpa using hz
    · rw [hγ _ ⟨hs.1,(show s < (1:ℝ) from lt_of_le_of_ne hs.2 he)⟩]
      exact hY (F.maps (α.interior _ ⟨hs.1,(show s < (1:ℝ) from lt_of_le_of_ne hs.2 he)⟩))
  have hηOut:∀s∈Ioc (0:ℝ) 1,η.extend s∈(actualFlower L i)ᶜ:=by
    intro s hs
    rw [Path.extend_apply _ ⟨hs.1.le,hs.2⟩]
    by_cases he:s=1
    · subst s;simpa using hz
    · rw [hη _ ⟨hs.1,(show s < (1:ℝ) from lt_of_le_of_ne hs.2 he)⟩]
      exact hY (F.maps (β.interior _ ⟨hs.1,(show s < (1:ℝ) from lt_of_le_of_ne hs.2 he)⟩))
  have hγPhase:=actual_proper_low_start_phase E F R α γ (fun s hs=>(hγ s hs).symm)
  have hηPhase:=actual_proper_low_start_phase E F R β η (fun s hs=>(hη s hs).symm)
  have hNew:=actual_AL_same_coarse_side_periodic_child hd hq hc hy Lold L O G hSub hyK ha hP hMin i hKF E R
    γ.continuous_extend η.continuous_extend hγOut hηOut k
    (by simpa using hx'') (by simpa using hx'C) (by simpa using hxNo) (by simpa using hx'No)
    hFree hα hβ hγPhase hηPhase
  rw [htEq',←hPet] at hNew
  simpa using hNew

end GeneralMultibrot.ActualALMeasuredSelection
