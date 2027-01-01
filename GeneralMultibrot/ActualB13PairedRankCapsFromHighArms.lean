/- Exact relative cap class before imposing a common deck.
Each of the two endpoint arms can carry its own literal real
angle on each side. At their SAME genuine high base the reverse
and forward arms give the true relative cap, including every
full-turn difference. This avoids rechoosing a hybrid log or
making an implicit independent shift of the two cap endpoints. -/
module
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13NormalizedCapHeights
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_paired_rank_caps_from_high_arms {d M:ℕ}(hd:2≤d)
    {a b x x' y y':ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {H A₀ A B C D:ℝ}(hH:0<H)
    (hAx:A∈landingAngles d hd a x)(hBx:B∈landingAngles d hd a x')
    (hCy:C∈landingAngles d hd b y)(hDy:D∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hx':x'∉positivePostcritical d a)
    (hy:y∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (F:ℂ≃ₜℂ)(hMap:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hA:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ A) (highPhysicalArm hd b y H A₀ C))
    (hB:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x' H A₀ B) (highPhysicalArm hd b y' H A₀ D))
    {s s':ℝ}(hs:0<s)(hs':0<s'):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a x x' A B s)
      (directPhysicalRankCap hd b y y' C D s'):=by
  let r:=highPhysicalArm hd a x H A₀ A
  let u:=highPhysicalArm hd a x' H A₀ B
  let r':=highPhysicalArm hd b y H A₀ C
  let u':=highPhysicalArm hd b y' H A₀ D
  have hxM:x∈(finitePostcritical d a M)ᶜ:=fun h=>hx (finitePostcritical_subset_positive d a M h)
  have hEnd:(F∘r) 1∈(finitePostcritical d b M)ᶜ:=by
    apply hMap
    change r 1∈(finitePostcritical d a M)ᶜ
    rw[show r 1=x by simp[r,highPhysicalArm]]
    exact hxM
  have hReverse:=hA.reverse hEnd
  have hJoin:reversePath (F∘r) 1=(F∘u) 0:=by
    change F (r (1-1))=F (u 0)
    rw[sub_self]
    congr 1
    exact ((actual_high_physical_arm_path hd ha (A₀:=A₀) hH hAx).2.2.1).trans
      ((actual_high_physical_arm_path hd ha (A₀:=A₀) hH hBx).2.2.1).symm
  have hCat:=hReverse.cat hB hJoin
  have hX:EqOn (F∘cat (reversePath r) u) (cat (reversePath (F∘r)) (F∘u)) I₁:=by
    intro t ht
    simp only[Function.comp_def,ActualB13LandedPathClass.join,reversePath]
    split_ifs <;> rfl
  have hCat':Lnd (finitePostcritical d b M)ᶜ (F∘cat (reversePath r) u) (cat (reversePath r') u'):=
    hCat.congr hX.symm (fun _ _=>rfl)
  have hLeft:=((actual_high_arms_relative_cap hd ha hx (A₀:=A₀) hH hAx hBx).mono
    (compl_subset_compl.2 (finitePostcritical_subset_positive d a M))).comp F.continuous hMap
  have hRight:=(actual_high_arms_relative_cap hd hb hy (A₀:=A₀) hH hCy hDy).mono
    (compl_subset_compl.2 (finitePostcritical_subset_positive d b M))
  have hCap:=hLeft.symm.trans (hCat'.trans hRight)
  exact actual_normalized_paired_cap_heights hd ha hb hs hs' hAx hBx hCy hDy hx hx' hy hy'
    F F.continuous hMap hCap

end GeneralMultibrot.ActualNormalizedFilledEnd
