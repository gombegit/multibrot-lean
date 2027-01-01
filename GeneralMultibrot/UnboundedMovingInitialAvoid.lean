/- Actual initial marked puncture avoidance from the center, no
quasiconformal compactness assumption. A near-puncture collision
would give a genuinely short nontrivial deck lift and contradict
the uniform actual center injection on a slightly enlarged disk. -/
module
public import GeneralMultibrot.UnboundedMovingPeripheral
public import GeneralMultibrot.UnboundedDelaySchottky
public import GeneralMultibrot.ActualHolomorphicMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingPeripheral GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.Slod
open GeneralMultibrot.ElementarySchottkyConsequences GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedMovingInitialAvoid
set_option maxHeartbeats 1500000

lemma omit_lower {e:ℝ}(he:0<e):
    ∃m:ℝ,0<m∧∀ T:ℂ→ℂ,DifferentiableOn ℂ T (ball 0 1)→
      (∀z∈ball (0:ℂ) 1,T z≠0∧T z≠1)→e≤‖T 0‖→
      ∀z:ℂ,‖z‖≤1/2→m≤‖T z‖:=by
  obtain ⟨S,hS⟩:=schottky (1/e)
  refine ⟨1/max S 1,by positivity,?_⟩
  intro T hT h01 h0 z hz
  have hzD:z∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have h:=hS (fun z=>(T z)⁻¹) (hT.inv fun t ht=>(h01 t ht).1)
    (fun t ht=>⟨inv_ne_zero (h01 t ht).1,fun hh=>(h01 t ht).2 (inv_eq_one.1 hh)⟩)
    (by rw [norm_inv,one_div];exact inv_anti₀ he h0) z hz
  have hp:=norm_pos_iff.2 (h01 z hzD).1
  rw [norm_inv] at h
  rw [one_div,inv_le_comm₀ (by positivity) hp]
  exact h.trans (le_max_left _ _)

/-- A collision between a true moving marked disk and a moving
positive critical-orbit point is excluded. The labels z_l coincide
with punctures at the center only, not at any other parameter. -/
theorem actual_initial_avoid:
    ∃r B:ℝ,0<r∧r≤1/2∧1≤B∧
    ∀(ι:Type)(W:Finset ℂ)(w:ι→ℂ→ℂ)(M:Motion),
      2≤W.card→(W:Set ℂ)=range (fun i=>w i 0) →
      (∀i,DifferentiableOn ℂ (w i) (ball 0 1))→
      (∀i j,∀t∈ball (0:ℂ) 1,w i t=w j t→w i 0=w j 0)→
      (∀i,∀t∈ball (0:ℂ) 1,M.H t (w i 0)=w i t)→
      ∀Z:ℂ→ℂ,DifferentiableOn ℂ Z (ball 0 1)→Z 0∈(W:Set ℂ)→
      (∀t∈ball (0:ℂ) 1,t≠0→∀i,Z t≠w i t)→
      ∀(P:ℂ→ℂ)(α:ℂ),Based (W:Set ℂ)ᶜ α P→
      ∀δ:ℝ,0<δ→InjOn P (ball 0 (1-δ))→
      ∀t:ℂ,‖t‖<r→∀u∈ball (0:ℂ) (1-B*δ),M.H t (P u)≠Z t:=by
  obtain ⟨m,hm0,hm⟩:=omit_lower (Real.exp_pos (-200))
  obtain ⟨S,hS0,hSq⟩:=UnboundedDelaySchottky.omit_bound schottky (R':=1/2) (R:=1)
    (by norm_num) (by norm_num)
  set B:=2+4*Real.exp (1/10) with hB
  have hB1:1≤B:=by rw [hB];linarith [Real.exp_pos (1/10)]
  refine ⟨min (1/2) (m/S),B,by positivity,min_le_left _ _,hB1,?_⟩
  intro ι W w M hCard hW hwD hwI hwM Z hZD hZ0 hZne P α hP δ hδ hInj t ht u hu he
  have ht1:‖t‖<1/2:=ht.trans_le (min_le_left _ _)
  have ht2:S*‖t‖<m:=by
    have h:=ht.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hS0,mul_comm] at h
  have htD:t∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have huD:u∈ball (0:ℂ) 1:=ball_subset_ball (by nlinarith) hu
  have hxW:P u∉(W:Set ℂ):=hP.maps u huD
  obtain ⟨i,hi⟩:=hW ▸ hZ0
  change w i 0=Z 0 at hi
  have hiW:w i 0∈W:=by change w i 0∈(W:Set ℂ);rw [hW];exact mem_range_self i
  classical
  obtain ⟨y,hy,hymin⟩:=(W.erase (w i 0)).exists_min_image (fun y=>‖y-w i 0‖)
    (by rw [←Finset.card_pos,Finset.card_erase_of_mem hiW];omega)
  rw [Finset.mem_erase] at hy
  have hyW:y∈(W:Set ℂ):=hy.2
  obtain ⟨j,rfl⟩:=hW ▸ hyW
  have hne:∀s∈ball (0:ℂ) 1,w j s-w i s≠0:=by
    intro s hs h
    exact hy.1 (hwI j i s hs (sub_eq_zero.1 h))
  have hdd:DifferentiableOn ℂ (fun s=>w j s-w i s) (ball 0 1):=(hwD j).sub (hwD i)
  have h1:=hSq (fun s=>(Z s-w i s)/(w j s-w i s))
    ((hZD.sub (hwD i)).div hdd hne)
    (by rw [←hi];simp)
    (fun s hs h0 h=>by
      rw [div_eq_zero_iff,or_iff_left (hne s hs),sub_eq_zero] at h
      exact hZne s hs h0 i h)
    (fun s hs h=>by
      rw [div_eq_one_iff_eq (hne s hs),sub_left_inj] at h
      by_cases h0:s=0
      · rw [h0,←hi] at h
        exact hy.1 h.symm
      · exact hZne s hs h0 j h)
    t (mem_ball_zero_iff.2 ht1)
  have hMx:∀s∈ball (0:ℂ) 1,∀q,M.H s (P u)≠w q s:=by
    intro s hs q h
    rw [←hwM q s hs] at h
    apply hxW
    rw [(M.H s).injective h,hW]
    exact mem_range_self q
  have h2:=hm (fun s=>(M.H s (P u)-w i s)/(w j s-w i s))
    (((M.hol _).sub (hwD i)).div hdd hne)
    (fun s hs=>⟨div_ne_zero (sub_ne_zero.2 (hMx s hs i)) (hne s hs),fun h=>by
      rw [div_eq_one_iff_eq (hne s hs),sub_left_inj] at h
      exact hMx s hs j h⟩)
  simp only [M.start] at h2
  have hσ:0<‖w j 0-w i 0‖:=norm_pos_iff.2 (hne 0 zero_D)
  have h3:‖P u-w i 0‖<Real.exp (-200)*‖w j 0-w i 0‖:=by
    by_contra! hn
    have h4:=h2 (by rwa [norm_div,le_div_iff₀ hσ]) t ht1.le
    rw [he] at h4
    linarith
  obtain ⟨u',hu',e1,e2,e3⟩:=actual_short_peripheral_loop hP W.finite_toSet.isClosed.isOpen_compl hiW hσ
    (fun z hz hzW=>by
      have hMin:=hymin z (Finset.mem_erase.2 ⟨hz.2,hzW⟩)
      have hLt:=mem_ball_iff_norm.1 hz.1
      linarith) huD h3
  have hDef:=dD_defect (mem_D.1 huD) (mem_D.1 hu') e3.le
  have hU:‖u‖<1-B*δ:=mem_ball_zero_iff.1 hu
  rw [←hB] at hDef
  have hU':‖u'‖<1-δ:=by
    by_contra! hn
    have h:=mul_le_mul_of_nonneg_left (show 1-‖u'‖≤δ by linarith) (show 0≤B by linarith)
    linarith
  exact e2 (hInj (mem_ball_zero_iff.2 (by nlinarith : ‖u‖<1-δ)) (mem_ball_zero_iff.2 hU') e1)

end GeneralMultibrot.UnboundedMovingInitialAvoid
