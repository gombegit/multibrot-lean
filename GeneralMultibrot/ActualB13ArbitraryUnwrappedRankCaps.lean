/- Independently unwrapped actual rank occurrences. Repeated
physical phases in a finite raw rank cycle may use different
integer lifts; a simultaneous deck shift of both cap endpoints
does not suffice. The calibrated actual high-arm classes and
one true exterior turn for each endpoint give the precise
relative cap at arbitrary independent unwrapped real labels. -/
module
public import GeneralMultibrot.ActualB13HighArmIntegerTurns
public import GeneralMultibrot.ActualB13NormalizedCapHeights
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_independently_unwrapped_rank_cap {d M:ℕ}(hd:2≤d)
    {a b x x' y y':ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {R H A₀ A B U V:ℝ}(hR:0<R)(hH:R≤H)
    (hAx:A∈landingAngles d hd a x)(hBx:B∈landingAngles d hd a x')
    (hAy:A∈landingAngles d hd b y)(hBy:B∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hx':x'∉positivePostcritical d a)
    (hy:y∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (hUA:phaseAngle U=phaseAngle A)(hVB:phaseAngle V=phaseAngle B)
    (F:ℂ≃ₜℂ)(hMap:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hA:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ A) (highPhysicalArm hd b y H A₀ A))
    (hB:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x' H A₀ B) (highPhysicalArm hd b y' H A₀ B))
    {s s':ℝ}(hs:0<s)(hs':0<s'):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a x x' U V s)
      (directPhysicalRankCap hd b y y' U V s'):=by
  have hUAx:U∈landingAngles d hd a x:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle U)) _ _
    rw[hUA];exact hAx
  have hUAy:U∈landingAngles d hd b y:=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle U)) _ _
    rw[hUA];exact hAy
  have hVBx:V∈landingAngles d hd a x':=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle V)) _ _
    rw[hVB];exact hBx
  have hVBy:V∈landingAngles d hd b y':=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle V)) _ _
    rw[hVB];exact hBy
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hUA
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hVB
  have hAj:U=A+j:=by linarith
  have hBk:V=B+k:=by linarith
  have hU:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ U) (highPhysicalArm hd b y H A₀ U):=by
    rw[hAj]
    exact actual_paired_high_arm_integer_shift hd ha hb hR hH hAx hAy F hMap hOuter hA j
  have hV:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x' H A₀ V) (highPhysicalArm hd b y' H A₀ V):=by
    rw[hBk]
    exact actual_paired_high_arm_integer_shift hd ha hb hR hH hBx hBy F hMap hOuter hB k
  let r:=highPhysicalArm hd a x H A₀ U
  let u:=highPhysicalArm hd a x' H A₀ V
  let r':=highPhysicalArm hd b y H A₀ U
  let u':=highPhysicalArm hd b y' H A₀ V
  have hxM:x∈(finitePostcritical d a M)ᶜ:=fun h=>hx (finitePostcritical_subset_positive d a M h)
  have hEnd:(F∘r) 1∈(finitePostcritical d b M)ᶜ:=by
    apply hMap
    change r 1∈(finitePostcritical d a M)ᶜ
    rw[show r 1=x by simp[r,highPhysicalArm]]
    exact hxM
  have hReverse:=hU.reverse hEnd
  have hJoin:reversePath (F∘r) 1=(F∘u) 0:=by
    change F (r (1-1))=F (u 0)
    rw[sub_self]
    congr 1
    exact ((actual_high_physical_arm_path hd ha (A₀:=A₀) (hR.trans_le hH) hUAx).2.2.1).trans
      ((actual_high_physical_arm_path hd ha (A₀:=A₀) (hR.trans_le hH) hVBx).2.2.1).symm
  have hCat:=hReverse.cat hV hJoin
  have hX:EqOn (F∘cat (reversePath r) u) (cat (reversePath (F∘r)) (F∘u)) I₁:=by
    intro t ht
    simp only[Function.comp_def,ActualB13LandedPathClass.join,reversePath]
    split_ifs <;> rfl
  have hCat':Lnd (finitePostcritical d b M)ᶜ (F∘cat (reversePath r) u) (cat (reversePath r') u'):=
    hCat.congr hX.symm (fun _ _=>rfl)
  have hLeft:=((actual_high_arms_relative_cap hd ha hx (A₀:=A₀) (hR.trans_le hH) hUAx hVBx).mono
    (compl_subset_compl.2 (finitePostcritical_subset_positive d a M))).comp F.continuous hMap
  have hRight:=(actual_high_arms_relative_cap hd hb hy (A₀:=A₀) (hR.trans_le hH) hUAy hVBy).mono
    (compl_subset_compl.2 (finitePostcritical_subset_positive d b M))
  have hCap:=hLeft.symm.trans (hCat'.trans hRight)
  exact actual_normalized_paired_cap_heights hd ha hb hs hs' hUAx hVBx hUAy hVBy hx hx' hy hy'
    F F.continuous hMap hCap

end GeneralMultibrot.ActualNormalizedFilledEnd
