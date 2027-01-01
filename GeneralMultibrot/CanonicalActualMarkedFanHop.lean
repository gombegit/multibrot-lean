/-
Private general-degree Multibrot. Realize the actual fine adjacent-side
hop over a genuine fan-tip mark by the checked short circular
crosscut and one actual reflected ordinary inverse. Both ideal
endpoint coordinates belong to the prescribed adjacent real
intervals (not arbitrary modulo-turn phases). Its entire physical
image lies in D and it meets the genuine fine cusp ray inside
that D. This is the physical AL6.3 initial/terminal fan-hop
construction; coarse side/deck compatibility is supplied separately.
-/
module
public import GeneralMultibrot.CanonicalActualFanHopCrosscut
public import GeneralMultibrot.CanonicalActualLocalOrdinaryInverse
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Realized adjacent marked-side hop around actual fine cusp on
the physical fine ordinary exterior. No local connectivity of
either the fine or filled coarse continuum. -/
theorem actual_marked_fan_hop_bounded_time {K A Y : Set ℂ} {φ θ ψ ξ P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ) (hKA : K⊆A)
    (hYA : Y⊆Aᶜ) (F : AF Y N P h) (R : ReflectedOrdinaryEnd ξ P h)
    {a x b : ℝ} (hax : a<x) (hxb : x<b)
    {q : ℂ} (hq : ‖q‖=1)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioi 0)) (hγE : ∀ t>0,γ t∈exterior)
    (hγQ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    (hγq : Tendsto (θ∘ψ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    {D : Set ℂ} {δ : ℝ} (hδ : 0<δ)
    (hD : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D) :
    ∃ β : ProperIdealPath h 0 0 (Ioo a x) (Ioo x b),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈D)∧
      ∃ t∈Ioo (0:I) 1,∃ u∈Ioc (0:ℝ) 1,P (β.path t)=ψ (γ u) := by
  let Q := R.axisPhase x
  have hQN : ‖Q‖=1 := R.axisPhase_norm x
  have hQ : Q≠0 := norm_pos_iff.mp (hQN.symm ▸ one_pos)
  have hQi : ‖Q⁻¹‖=1 := by rw [norm_inv,hQN,inv_one]
  obtain ⟨ε,hε,g,hgc,hgQ,hgNear,hgAxis,hgExt⟩ := actual_local_ordinary_mark_inverse E' hYA F R x
  let l := (max a (x-1/4)+x)/2
  let u := (min b (x+1/4)+x)/2
  have hmax : max a (x-1/4)<x := max_lt hax (by linarith)
  have hmin : x<min b (x+1/4) := lt_min hxb (by linarith)
  have hl : l∈Ioo a x := by
    dsimp [l]
    constructor <;> linarith [le_max_left a (x-1/4)]
  have hu : u∈Ioo x b := by
    dsimp [u]
    constructor <;> linarith [min_le_left b (x+1/4)]
  have hlnear : x-1/4<l := by dsimp [l];linarith [le_max_right a (x-1/4)]
  have hunear : u<x+1/4 := by dsimp [u];linarith [min_le_right b (x+1/4)]
  have hNearPhase {v w : ℝ} (hv : |v-x|<1/4) (hw : |w-x|<1/4)
      (he : R.axisPhase v=R.axisPhase w) : v=w := by
    obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
    have hn₁ : (-1:ℝ)<(n:ℝ) := by linarith [(abs_lt.mp hv).2,(abs_lt.mp hw).1]
    have hn₂ : (n:ℝ)<1 := by linarith [(abs_lt.mp hv).1,(abs_lt.mp hw).2]
    have h₁ : -1<n := by exact_mod_cast hn₁
    have h₂ : n<1 := by exact_mod_cast hn₂
    have h0 : n=0 := by omega
    simpa [h0] using hn.symm
  have hlQ : R.axisPhase l≠Q := fun he=>hl.2.ne
    (hNearPhase (by rw [abs_lt];constructor <;> linarith [hl.2,hlnear])
      (by simp) he)
  have huQ : R.axisPhase u≠Q := fun he=>hu.1.ne'
    (hNearPhase (by rw [abs_lt];constructor <;> linarith [hu.1,hunear])
      (by simp) he)
  have hγ1 : γ 1≠0 := norm_pos_iff.mp (one_pos.trans (hγE _ zero_lt_one))
  have hγ1Q : (γ 1)⁻¹≠Q⁻¹ := fun he=>by
    have h := hγE 1 zero_lt_one
    change 1<‖γ 1‖ at h
    rw [inv_injective he,hQN] at h
    exact (lt_irrefl _) h
  let R₀ := min (ε/3) (min (dist (R.axisPhase l) Q)
      (min (dist (R.axisPhase u) Q) (dist ((γ 1)⁻¹) Q⁻¹)))
  have hR₀ : 0<R₀ := lt_min (by positivity) (lt_min (dist_pos.mpr hlQ)
    (lt_min (dist_pos.mpr huQ) (dist_pos.mpr hγ1Q)))
  obtain ⟨r,hr,hrHalf,hShort,hCut⟩ := actual_fan_hop_short_crosscut E E' hKA hq hQN
    hγc hγE hγQ hγq hδ hD hR₀
  have hrε : r<ε/3 := hr.2.trans_le (min_le_left _ _)
  have hrl : r<dist (R.axisPhase l) Q :=
    hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hru : r<dist (R.axisPhase u) Q :=
    hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrγ : r<dist ((γ 1)⁻¹) Q⁻¹ :=
    hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let f : ℝ→ℝ := fun y=>dist (R.axisPhase y) Q
  have hfc : Continuous f := continuous_dist.comp
    ((continuous_exp.comp ((continuous_ofReal.comp R.bc).mul continuous_const)).prodMk continuous_const)
  have hf0 : f x=0 := dist_self Q
  obtain ⟨s,hs,hsr⟩ := intermediate_value_Icc' hl.2.le hfc.continuousOn
    (show r∈Icc (f x) (f l) from ⟨hf0.symm ▸ hr.1.le,hrl.le⟩)
  obtain ⟨t,ht,htr⟩ := intermediate_value_Icc hu.1.le hfc.continuousOn
    (show r∈Icc (f x) (f u) from ⟨hf0.symm ▸ hr.1.le,hru.le⟩)
  have hsx : s<x := lt_of_le_of_ne hs.2 (fun he=>by rw [he,hf0] at hsr;exact hr.1.ne' hsr.symm)
  have hxt : x<t := lt_of_le_of_ne ht.1 (fun he=>by rw [←he,hf0] at htr;exact hr.1.ne' htr.symm)
  have hsNear : |s-x|<1/4 := by rw [abs_lt];constructor <;> linarith [hs.1,hsx,hlnear]
  have htNear : |t-x|<1/4 := by rw [abs_lt];constructor <;> linarith [ht.2,hxt,hunear]
  let L := (R.axisPhase s)⁻¹
  let M := (R.axisPhase t)⁻¹
  have hL : L∈sphere (0:ℂ) 1∩sphere Q⁻¹ r := by
    refine ⟨mem_sphere_zero_iff_norm.mpr (by rw [show L=(R.axisPhase s)⁻¹ from rfl,
      norm_inv,R.axisPhase_norm,inv_one]),mem_sphere.mpr ?_⟩
    rw [show L=(R.axisPhase s)⁻¹ from rfl,dist_inv_inv₀ (norm_pos_iff.mp (R.axisPhase_norm s ▸ one_pos)) hQ,
      R.axisPhase_norm,hQN,mul_one,div_one]
    exact hsr
  have hM : M∈sphere (0:ℂ) 1∩sphere Q⁻¹ r := by
    refine ⟨mem_sphere_zero_iff_norm.mpr (by rw [show M=(R.axisPhase t)⁻¹ from rfl,
      norm_inv,R.axisPhase_norm,inv_one]),mem_sphere.mpr ?_⟩
    rw [show M=(R.axisPhase t)⁻¹ from rfl,dist_inv_inv₀ (norm_pos_iff.mp (R.axisPhase_norm t ▸ one_pos)) hQ,
      R.axisPhase_norm,hQN,mul_one,div_one]
    exact htr
  have hLM : L≠M := fun he=>
    (hsx.trans hxt).ne (hNearPhase hsNear htNear (inv_injective he))
  have hDist : dist Q⁻¹ (0:ℂ)=1 := by rw [dist_zero_right,hQi]
  let a₀ := ((0:ℂ)-Q⁻¹).arg-Real.arccos (r/2)
  let b₀ := ((0:ℂ)-Q⁻¹).arg+Real.arccos (r/2)
  have hab : a₀<b₀ := by dsimp [a₀,b₀];linarith [TauCeti.arccos_div_two_mul_pos (show (0:ℝ)<1 by norm_num) (show r<2*1 by linarith)]
  have hPair : sphere (0:ℂ) 1∩sphere Q⁻¹ r=
      {circleMap Q⁻¹ r a₀,circleMap Q⁻¹ r b₀} := by
    simpa [a₀,b₀] using TauCeti.sphere_inter_sphere_eq_pair_circleMap hDist hr.1 (show r<2*1 by linarith)
  have hOpen : ball (0:ℂ) 1∩sphere Q⁻¹ r=circleMap Q⁻¹ r '' Ioo a₀ b₀ := by
    simpa [a₀,b₀] using TauCeti.ball_inter_sphere_eq_circleMap_image_Ioo hDist hr.1 (show r<2*1 by linarith)
  have hClosed : closedBall (0:ℂ) 1∩sphere Q⁻¹ r=circleMap Q⁻¹ r '' Icc a₀ b₀ := by
    simpa [a₀,b₀] using TauCeti.closedBall_inter_sphere_eq_circleMap_image_Icc hDist hr.1 (show r<2*1 by linarith)
  let z : I→ℂ := fun v=>circleMap Q⁻¹ r (a₀+(v:ℝ)*(b₀-a₀))
  have hzC : Continuous z := (continuous_circleMap _ _).comp (by fun_prop)
  have hz0 : z 0=circleMap Q⁻¹ r a₀ := by simp [z]
  have hz1 : z 1=circleMap Q⁻¹ r b₀ := by simp [z]
  have hzOpen (v : I) (hv : v∈Ioo (0:I) 1) : z v∈ball (0:ℂ) 1∩sphere Q⁻¹ r := by
    rw [hOpen]
    refine ⟨a₀+(v:ℝ)*(b₀-a₀),⟨?_,?_⟩,rfl⟩
    · linarith [mul_pos (show (0:ℝ)<(v:ℝ) from hv.1) (sub_pos.mpr hab)]
    · have h := mul_lt_mul_of_pos_right (show (v:ℝ)<1 from hv.2) (sub_pos.mpr hab)
      linarith
  have hzClosed (v : I) : z v∈closedBall (0:ℂ) 1∩sphere Q⁻¹ r := by
    rw [hClosed]
    refine ⟨a₀+(v:ℝ)*(b₀-a₀),⟨?_,?_⟩,rfl⟩
    · linarith [mul_nonneg v.2.1 (sub_nonneg.mpr hab.le)]
    · have h := mul_le_mul_of_nonneg_right v.2.2 (sub_nonneg.mpr hab.le)
      linarith
  have hzN (v : I) : 1/2<‖z v‖ := by
    have he := mem_sphere.mp (hzClosed v).2
    have h := norm_sub_norm_le Q⁻¹ (z v)
    rw [hQi,←dist_eq_norm,dist_comm,he] at h
    linarith
  have hzInv (v : I) : (z v)⁻¹∈ball Q ε := by
    apply mem_ball.mpr
    have hz' := norm_pos_iff.mp (show 0<‖z v‖ from by linarith [hzN v])
    have hQi' : Q⁻¹≠0 := inv_ne_zero hQ
    rw [show Q=(Q⁻¹)⁻¹ from (inv_inv _).symm,dist_inv_inv₀ hz' hQi',hQi,mul_one,
      mem_sphere.mp (hzClosed v).2]
    apply (div_lt_iff₀ (show (0:ℝ)<‖z v‖ from by linarith [hzN v])).mpr
    nlinarith [hzN v,hrε,hε]
  let w : I→ℂ := fun v=>(z v)⁻¹
  have hwc : Continuous w := hzC.inv₀ fun v=>norm_pos_iff.mp (by linarith [hzN v])
  let γ₀ : C(I,ℂ) := ⟨g∘w,hgc.comp_continuous hwc hzInv⟩
  have hMid (v : I) (hv : v∈Ioo (0:I) 1) :
      γ₀ v∈S h∧P (γ₀ v)=ψ (w v)∧P (γ₀ v)∈D := by
    have hwE : w v∈exterior := by
      change 1<‖(z v)⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (by linarith [hzN v])).mpr (mem_ball_zero_iff.mp (hzOpen v hv).1)
    obtain ⟨hS,he⟩ := hgExt _ (hzInv v) hwE
    exact ⟨hS,he,he.symm ▸ hCut _ (hzOpen v hv)⟩
  have hEndPair : (z 0=L∧z 1=M)∨(z 0=M∧z 1=L) := by
    have hLp : L∈({z 0,z 1}:Set ℂ) := by rw [hz0,hz1,←hPair];exact hL
    have hMp : M∈({z 0,z 1}:Set ℂ) := by rw [hz0,hz1,←hPair];exact hM
    rcases hLp with hL|hL <;> rcases hMp with hM|hM
    · exact False.elim (hLM (hL.trans hM.symm))
    · exact Or.inl ⟨hL.symm,hM.symm⟩
    · exact Or.inr ⟨hM.symm,hL.symm⟩
    · exact False.elim (hLM (hL.trans hM.symm))
  have hAt {v : I} {y : ℝ} (hy : |y-x|<1/4) (he : z v=(R.axisPhase y)⁻¹) :
      (γ₀ v).im=0∧(γ₀ v).re=y := by
    have hwe : w v=R.axisPhase y := by dsimp [w];rw [he,inv_inv]
    obtain ⟨h0,h1⟩ := hgAxis (w v) (hzInv v) (hwe.symm ▸ R.axisPhase_norm y)
    exact ⟨h0,hNearPhase (hgNear _ (hzInv v)) hy (h1.trans hwe)⟩
  have hβcont : ContinuousOn (fun v : ℝ=>(γ v)⁻¹) (Ioi 0) :=
    hγc.inv₀ fun v hv=>norm_pos_iff.mp (one_pos.trans (hγE v hv))
  have hβD : ∀ v>0,(γ v)⁻¹∈ball (0:ℂ) 1 := fun v hv=>by
    rw [mem_ball_zero_iff,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hγE v hv)
  obtain ⟨j,hj,hjr⟩ := approach_hits_all_small_circles hβcont (hγQ.inv₀ hQ) zero_lt_one hγ1Q
    hr.1 hrγ
  have hjCut : (γ j)⁻¹∈ball (0:ℂ) 1∩sphere Q⁻¹ r := ⟨hβD j hj.1,hjr⟩
  obtain ⟨v,hv,hve⟩ := hOpen.subset hjCut
  let t₀ : I := ⟨(v-a₀)/(b₀-a₀), (div_pos (sub_pos.mpr hv.1) (sub_pos.mpr hab)).le,
    ((div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hv.2])).le⟩
  have ht₀ : t₀∈Ioo (0:I) 1 := ⟨div_pos (sub_pos.mpr hv.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hv.2])⟩
  have ht₀z : z t₀=(γ j)⁻¹ := by
    change circleMap Q⁻¹ r (a₀+((v-a₀)/(b₀-a₀))*(b₀-a₀))=_
    rw [show a₀+((v-a₀)/(b₀-a₀))*(b₀-a₀)=v by field_simp;ring]
    exact hve
  have hHit : P (γ₀ t₀)=ψ (γ j)  := by
    rw [(hMid t₀ ht₀).2.1]
    change ψ ((z t₀)⁻¹)=_
    rw [ht₀z,inv_inv]
  rcases hEndPair with ⟨he₀,he₁⟩|⟨he₀,he₁⟩
  · have h0 := hAt hsNear he₀
    have h1 := hAt htNear he₁
    let β : ProperIdealPath h 0 0 (Ioo a x) (Ioo x b) :=
      ⟨γ₀,fun v hv=>(hMid v hv).1,⟨h0.2.symm ▸ ⟨hl.1.trans_le hs.1,hsx⟩,h0.1⟩,
        ⟨h1.2.symm ▸ ⟨hxt,ht.2.trans_lt hu.2⟩,h1.1⟩⟩
    exact ⟨β,fun v hv=>(hMid v hv).2.2,t₀,ht₀,j,hj,hHit⟩
  · have h0 := hAt htNear he₀
    have h1 := hAt hsNear he₁
    have hsym {v : I} (hv : v∈Ioo (0:I) 1) : unitInterval.symm v∈Ioo (0:I) 1 := by
      change 0<1-(v:ℝ)∧1-(v:ℝ)<1
      exact ⟨sub_pos.mpr hv.2,sub_lt_self _ (show (0:ℝ)<(v:ℝ) from hv.1)⟩
    let β : ProperIdealPath h 0 0 (Ioo a x) (Ioo x b) :=
      ⟨⟨γ₀∘unitInterval.symm,γ₀.continuous.comp unitInterval.continuous_symm⟩,
        fun v hv=>(hMid _ (hsym hv)).1,
        by simpa using (show (γ₀ 1).re∈Ioo a x∧(γ₀ 1).im=0 from
          ⟨h1.2.symm ▸ ⟨hl.1.trans_le hs.1,hsx⟩,h1.1⟩),
        by simpa using (show (γ₀ 0).re∈Ioo x b∧(γ₀ 0).im=0 from
          ⟨h0.2.symm ▸ ⟨hxt,ht.2.trans_lt hu.2⟩,h0.1⟩)⟩
    refine ⟨β,fun v hv=>(hMid _ (hsym hv)).2.2,unitInterval.symm t₀,hsym ht₀,j,hj,?_⟩
    change P (γ₀ (unitInterval.symm (unitInterval.symm t₀)))=_
    rw [unitInterval.symm_symm,hHit]

/-- Unrestricted positive-time version, retaining the original interface. -/
theorem actual_marked_fan_hop {K A Y : Set ℂ} {φ θ ψ ξ P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ) (hKA : K⊆A)
    (hYA : Y⊆Aᶜ) (F : AF Y N P h) (R : ReflectedOrdinaryEnd ξ P h)
    {a x b : ℝ} (hax : a<x) (hxb : x<b)
    {q : ℂ} (hq : ‖q‖=1)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioi 0)) (hγE : ∀ t>0,γ t∈exterior)
    (hγQ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    (hγq : Tendsto (θ∘ψ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    {D : Set ℂ} {δ : ℝ} (hδ : 0<δ)
    (hD : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D) :
    ∃ β : ProperIdealPath h 0 0 (Ioo a x) (Ioo x b),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈D)∧
      ∃ t∈Ioo (0:I) 1,∃ u>0,P (β.path t)=ψ (γ u) := by
  obtain ⟨β,hβ,t,ht,u,hu,he⟩ := actual_marked_fan_hop_bounded_time E E' hKA hYA F R
    hax hxb hq hγc hγE hγQ hγq hδ hD
  exact ⟨β,hβ,t,ht,u,hu.1,he⟩

end GeneralMultibrot.CanonicalFullContinuum
