/- Exact nested round-image collars of every depth of a genuine
bounded satellite tower, with quantitative global QC compositions.
The central exclusion uses literal phase residues; in particular a
critical-zero flower is always index zero here. -/
module
public import GeneralMultibrot.ActualGRBoundedTowerShift
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRThreeStageUniformTubing
open GeneralMultibrot.ActualGRLocalControlledReturn GeneralMultibrot.ActualGRStageZeroAnchors
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualGRRoundImageTower
set_option maxHeartbeats 2300000

lemma actual_green_three_quarters_in_round8 {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    {z|greenPotential d c z<3/4}⊆ball (0:ℂ) 8:=by
  intro z hz
  have hC:‖c‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc)
  have he:=greenPotential_error d hd c z
  have hLog:logPlus z<3/4+Real.log 3:=by
    have h:=Real.log_le_log (show 0<1+‖c‖ by positivity) (show 1+‖c‖≤3 by linarith)
    change greenPotential d c z<3/4 at hz
    linarith [(abs_le.1 he).2]
  have hE:Real.exp (3/4)<8/3:=by
    have h1:Real.exp 1<(3:ℝ):=Real.exp_one_lt_three
    have h3:Real.exp 3<(3:ℝ)^3:=by
      rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
      simpa only [Nat.cast_ofNat,mul_one] using (pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num : (3:ℕ)≠0))
    have h4:(Real.exp (3/4))^4<(8/3:ℝ)^4:=by
      rw [←Real.exp_nat_mul,show (4:ℕ)*(3/4:ℝ)=3 by norm_num]
      exact h3.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num:4≠0)).1 h4
  have h8:3/4+Real.log 3<Real.log 8:=by
    apply (Real.lt_log_iff_exp_lt (by norm_num : 0<(8:ℝ))).2
    rw [Real.exp_add,Real.exp_log (by norm_num:0<(3:ℝ))]
    nlinarith
  have hN:0<max 1 ‖z‖:=zero_lt_one.trans_le (le_max_left _ _)
  have hMax:max 1 ‖z‖<8:=(Real.log_lt_log_iff hN (by norm_num)).1 (hLog.trans h8)
  exact mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hMax)

namespace BoundedTower
variable {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}

/-- Each preceding stage period really divides every later stage
period, by the genuine multiplication sequence. -/
lemma period_dvd (T:BoundedTower hd E c b){i j:ℕ}(h:i≤j):T.period i∣T.period j:=by
  induction j with
  | zero =>
    have hi:i=0:=by omega
    subst i
    exact dvd_rfl
  | succ j ih =>
    by_cases he:i=j+1
    · rw [he]
    · have hi:i≤j:=by omega
      rw [T.next j]
      exact (ih hi).trans (dvd_mul_right _ _)

/-- Return-multiple phase of the kth little fill is actually in
that same little fill. No set equality is silently assumed. -/
lemma zero_return_maps (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)(k:ℕ):
    MapsTo ((criticalIter d c)^[T.period (k+1)]) (T.zero k) (T.zero k):=by
  obtain ⟨R,hR,_⟩:=actual_stage_zero_return_divider hd E hE (T.S k)
  change littleFill R.L=T.zero k at hR
  rw [T.next k,←hR]
  exact fun _ hz=>littleFill_return_invariant R.L hz

/-- Deep phase falls into the exact residue-indexed earlier phase,
by actual return invariance of the larger little set. -/
lemma actual_deep_phase_mod {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}
    (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)
    {i k:ℕ}(hik:i≤k)(e:ℕ):
    (criticalIter d c)^[e] '' T.zero k⊆
      (criticalIter d c)^[e%T.period (i+1)] '' T.zero i:=by
  let f:=criticalIter d c
  let p:=T.period (i+1)
  have hInv:=BoundedTower.zero_return_maps T hE i
  have hK:=T.zero_nested hE hik
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(f^[p])^[e/p] z,(hInv.iterate (e/p)) (hK hz),?_⟩
  rw [←iterate_mul,←iterate_add_apply,Nat.mod_add_div]
  
/-- Central actual bouquet of level k≥1 is contained in its
preceding critical-zero little fill. -/
lemma actual_central_bouquet_subset_previous (T:BoundedTower hd E c b)
    (hE:∀c,E.chart c=parameterPhi d hd c)(k:ℕ)(hk:0<k):
    T.flower k 0⊆T.zero (k-1):=by
  intro z hz
  obtain ⟨j,hj,w,hw,hez⟩:=mem_iUnion₂.1 hz
  have hSub:T.zero k⊆T.zero (k-1):=T.zero_nested hE (Nat.sub_le _ _)
  have hInv:T.period (k-1+1)=T.period k:=by rw [show k-1+1=k by omega]
  have hK:=BoundedTower.zero_return_maps T hE (k-1)
  rw [hInv] at hK
  rw [←hez,add_zero,iterate_mul]
  exact (hK.iterate j) (hSub hw)
end BoundedTower

/-- True n-fold physical QC collar, retaining critical-zero fill,
outer domain bound, and exact absence of every other same-level
actual bush. -/
structure DeepGR {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}
    (T:BoundedTower hd E c b)(k:ℕ)(Δ:ℝ) where
  a:ℂ
  aM:a∈multibrotSet d
  J:ℂ≃ₜℂ
  bJ:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic J bJ
  Kbound:bJ.K≤Δ^k
  fillImage:J '' T.zero (k-1)=filledJuliaSet d a
  green:J.symm '' closedBall (0:ℂ) 8⊆{z|greenPotential d c z<3/4}
  exclude : ∀ (i : ℕ), (0 < i) → (i < T.period k) → Disjoint (J.symm '' closedBall (0:ℂ) 8) (T.flower k i)

/-- Every first-step physical source collar avoids the deeper phase
flower if the initial return residue is nonzero. -/
lemma actual_first_step_excludes_residue {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c:ℂ}{b:ℕ}(T:BoundedTower hd E c b){Δ:ℝ}
    (G:GRStep d (T.period 1) (T.period 2) c (T.zero 0) (T.zero 1) Δ)
    {k i:ℕ}(hk:1≤k)(hi:i%T.period 1≠0):
    Disjoint (G.G.J.symm '' closedBall (0:ℂ) 8) (T.flower k i):=by
  let n:=T.period 1
  let m:=T.period 2
  have hn:T.period 1∣T.period k:=BoundedTower.period_dvd T hk
  have hm:n∣m:=BoundedTower.period_dvd T (by norm_num:1≤2)
  have hmPos:0<m:=T.period_pos 2
  refine disjoint_left.2 ?_
  intro z hz hzF
  obtain ⟨j,hj,hze⟩:=mem_iUnion₂.1 hzF
  let e:=T.period k*j+i
  have heMod:e%m%n=i%n:=by
    rw [Nat.mod_mod_of_dvd _ hm]
    dsimp[e]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hn,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
  have heLt:e%m<m:=Nat.mod_lt _ hmPos
  have heNe:e%m%n≠0:=heMod ▸ hi
  have hzC:(z:ℂ)∈(criticalIter d c)^[e%m] '' T.zero 1:=BoundedTower.actual_deep_phase_mod T hE hk e hze
  have hzG:G.G.J.symm '' closedBall (0:ℂ) 8⊆G.G.R.L.V:=G.G.roundCollar.trans (subset_closure.trans G.G.R.L.closureIn)
  exact disjoint_left.1 (G.exclude _ heLt heNe) (hzG hz) hzC

/-- In the zero-residue case the whole actual deeper bouquet
corresponds to the exact shifted tower bouquet across J. -/
lemma actual_zero_residue_flower_transfer {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c:ℂ}{b:ℕ}(T:BoundedTower hd E c b){Δ:ℝ}
    (G:GRStep d (T.period 1) (T.period 2) c (T.zero 0) (T.zero 1) Δ)
    (T':BoundedTower hd E G.G.a b)
    (hQ:T'.relative=(fun i=>T.relative (i+1)))(hP:T'.period=shiftedRelativePeriod T.relative)
    (hK:∀i,T'.zero i=G.G.J '' T.zero (i+1))(k i:ℕ):
    G.G.J '' T.flower (k+1) (T.period 1*i)=T'.flower k i:=by
  have hPeriod:T.period 1*T'.period k=T.period (k+1):=by rw [hP];exact shiftedRelativePeriod_eq T k
  have hRel:T'.relative k=T.relative (k+1):=congrFun hQ k
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨j,hj,hwj⟩:=mem_iUnion₂.1 hw
    have he:T.period (k+1)*j+T.period 1*i=T.period 1*(T'.period k*j+i):=by rw [←hPeriod];ring
    rw [he] at hwj
    exact mem_iUnion₂.2 ⟨j,by rwa [hRel],(actual_shifted_tower_phase_image hd E hE T G T' hK k (T'.period k*j+i)) ▸ mem_image_of_mem G.G.J hwj⟩
  · intro hz
    obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.1 hz
    have he:T.period (k+1)*j+T.period 1*i=T.period 1*(T'.period k*j+i):=by rw [←hPeriod];ring
    rw [←actual_shifted_tower_phase_image hd E hE T G T' hK k (T'.period k*j+i),←he] at hzj
    obtain ⟨w,hw,hez⟩:=hzj
    exact ⟨w,mem_iUnion₂.2 ⟨j,by rwa [←hRel],hw⟩,hez⟩

/-- True all-depth exponential global-QC construction, by genuine
model Stage shift and exact phase exclusion at every stage. -/
theorem actual_all_depth_round_image_tower {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){b:ℕ}{Δ:ℝ}(hΔ:1≤Δ)
    (hAll:∀ (a:ℂ)(q s t:ℕ),q≤b→s≤b→t≤b→
      ∀ (P:Stage hd E a 1 q)(C:Stage hd E a (1*q) s)(D:Stage hd E a ((1*q)*s) t),
      ∀c∈D.copy,Nonempty (GRStep d (1*q) ((1*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ)):
    ∀k:ℕ,0<k→∀{c:ℂ},c∈RepellingInfinite d→∀ T:BoundedTower hd E c b,
      Nonempty (DeepGR T k Δ):=by
  intro k
  induction k with
  | zero=>intro h;omega
  | succ k ih=>
    intro hk c hc T
    obtain ⟨G⟩:=actual_first_bounded_tower_tubing hd E hAll T
    by_cases h0:k=0
    · subst k
      have hY:G.G.J.symm '' closedBall (0:ℂ) 8⊆G.G.R.L.V:=G.G.roundCollar.trans (subset_closure.trans G.G.R.L.closureIn)
      refine ⟨⟨G.G.a,G.G.aM,G.G.J,G.G.bJ,G.G.qc,by simpa using G.G.Kbound,by simpa using G.G.fillImage,
        hY.trans G.green,?_⟩⟩
      intro i hi hi'
      have himod:i%T.period 1≠0:=by rw [Nat.mod_eq_of_lt hi'];exact Nat.ne_of_gt hi
      exact actual_first_step_excludes_residue hd E hE T G le_rfl himod
    · have hk0:0<k:=Nat.pos_of_ne_zero h0
      obtain ⟨ha,T',hQ,hP,hK⟩:=actual_bounded_tower_shift hd E hE hc T G
      obtain ⟨W⟩:=ih hk0 ha T'
      let J:=G.G.J.trans W.J
      obtain ⟨bJ,hJ,hJK⟩:=actual_qc_comp_bound W.qc G.G.qc
      have hJ':NoWanderingDomains.IsQCAnalytic J bJ:=hJ
      have hKbound:bJ.K≤Δ^(k+1):=by
        rw [pow_succ]
        exact hJK.trans (mul_le_mul W.Kbound G.G.Kbound (zero_le_one.trans G.G.bJ.one_le_K) (pow_nonneg (zero_le_one.trans hΔ) _))
      have hFill:J '' T.zero (k+1-1)=filledJuliaSet d W.a:=by
        have hImg:=hK (k-1)
        have hidx:(k-1)+1=k:=by omega
        rw [hidx] at hImg
        rw [show k+1-1=k by omega,show (⇑J:ℂ→ℂ)=W.J∘G.G.J from rfl,image_comp,←hImg,W.fillImage]
      have hInc: J.symm '' closedBall (0:ℂ) 8⊆G.G.J.symm '' closedBall (0:ℂ) 8:=by
        rintro _ ⟨z,hz,rfl⟩
        exact ⟨W.J.symm z,ball_subset_closedBall (actual_green_three_quarters_in_round8 hd G.G.aM
          (W.green (mem_image_of_mem W.J.symm hz))),rfl⟩
      have hGreen:=hInc.trans (G.G.roundCollar.trans ((subset_closure.trans G.G.R.L.closureIn).trans G.green))
      refine ⟨⟨W.a,W.aM,J,bJ,hJ',hKbound,hFill,hGreen,?_⟩⟩
      intro i hi hi'
      by_cases he:i%T.period 1=0
      · have hnm:T.period 1*T'.period k=T.period (k+1):=by rw [hP];exact shiftedRelativePeriod_eq T k
        let j:=i/T.period 1
        have hij:i=T.period 1*j:=by have h:=Nat.mod_add_div i (T.period 1);rw [he,zero_add] at h;exact h.symm
        have hj:0<j:=Nat.pos_of_ne_zero (fun hj0=>hi.ne' (by simpa only [hj0,mul_zero] using hij))
        have hj':j<T'.period k:=by
          rw [hij,←hnm] at hi'
          exact Nat.lt_of_mul_lt_mul_left hi'
        refine disjoint_left.2 ?_
        intro z hz hzF
        have hz' : G.G.J z∈W.J.symm '' closedBall (0:ℂ) 8:=by
          obtain ⟨w,hw,rfl⟩:=hz
          exact ⟨w,hw,by simp[J]⟩
        have hzF':G.G.J z∈T'.flower k j:=by
          rw [hij] at hzF
          exact (actual_zero_residue_flower_transfer hd E hE T G T' hQ hP hK k j) ▸ mem_image_of_mem G.G.J hzF
        exact disjoint_left.1 (W.exclude j hj hj') hz' hzF'
      · exact (actual_first_step_excludes_residue hd E hE T G (by omega:1≤k+1) he).mono_left hInc
end GeneralMultibrot.ActualGRRoundImageTower
