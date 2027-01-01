/- Quantified actual hyperbolic-arclength subdivision of a physical
smooth arc into finitely many small relative-radius disks. The
bound is linear in its real intrinsic length; no geodesic choice
or derivative lower bound is used. -/
module
public import GeneralMultibrot.ActualDiskLoopLocalMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real
namespace GeneralMultibrot.ActualDiskArcBallCover
open GeneralMultibrot.ActualDiskLoopLocalMetric
open GeneralMultibrot.ActualDiskPunctureCurvature (D lam_disk)
open GeneralMultibrot.UnboundedCuspTheory (lam lam_nonneg)
set_option maxHeartbeats 2500000

/-- Subdivision using any actual continuous nondecreasing
arclength coordinate, allowing zero-speed pieces. -/
theorem actual_coordinate_ball_cover {γ:ℝ→ℂ}{H:ℝ→ℝ}{δ:ℝ}
    (hγ:MapsTo γ (Icc 0 1) D)
    (hH:ContinuousOn H (Icc 0 1))(hMono:MonotoneOn H (Icc 0 1))(hZero:H 0=0)
    (hδ:0<δ)
    (hSmall:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,|H t-H s|≤δ→γ t∈innerBall (γ s)):
    ∃N:ℕ,(N:ℝ)≤H 1/δ+1∧∃z:Fin N→ℂ,
      (∀i,z i∈D)∧(∀t∈Icc (0:ℝ) 1,∃i,γ t∈innerBall (z i)):=by
  let M:=H 1/δ
  let N:=⌊M⌋₊+1
  have hM:0≤M:=by
    apply div_nonneg _ hδ.le
    rw [←hZero]
    exact hMono (by simp) (by simp) zero_le_one
  have hN:(N:ℝ)≤M+1:=by
    dsimp [N]
    push_cast
    exact add_le_add_left (Nat.floor_le hM) _
  have hT:∀i:Fin N,∃s∈Icc (0:ℝ) 1,H s=(i.val:ℝ)*δ:=by
    intro i
    have hi:i.val≤⌊M⌋₊:=Nat.le_of_lt_succ i.2
    have hI:(i.val:ℝ)≤M:=(by exact_mod_cast hi : (i.val:ℝ)≤⌊M⌋₊).trans (Nat.floor_le hM)
    have hH1:(i.val:ℝ)*δ≤H 1:=(le_div_iff₀ hδ).1 hI
    apply isPreconnected_Icc.intermediate_value (show (0:ℝ)∈Icc 0 1 by simp)
      (show (1:ℝ)∈Icc 0 1 by simp) hH
    exact ⟨by rw [hZero];positivity,hH1⟩
  choose T hT₀ hT₁ using hT
  let z:Fin N→ℂ:=fun i=>γ (T i)
  refine ⟨N,hN,z,(fun i=>hγ (hT₀ i)),?_⟩
  intro t ht
  let k:=⌊H t/δ⌋₊
  have ht0:0≤H t:=by rw [←hZero];exact hMono (by simp) ht ht.1
  have ht1:H t≤H 1:=hMono ht (by simp) ht.2
  have hk:k≤⌊M⌋₊:=Nat.floor_mono (div_le_div_of_nonneg_right ht1 hδ.le)
  let i:Fin N:=⟨k,Nat.lt_succ_of_le hk⟩
  refine ⟨i,hSmall (T i) (hT₀ i) t ht ?_⟩
  have hLow:(k:ℝ)*δ≤H t:=(le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg ht0 hδ.le))
  have hHigh:H t<((k:ℝ)+1)*δ:=(div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
  rw [hT₁ i,show (i.val:ℝ)=(k:ℝ) from rfl,abs_of_nonneg (sub_nonneg.mpr hLow)]
  linarith

/-- Actual smooth disk arc hypotheses sufficient for genuine
hyperbolic arclength integration on every closed subinterval. -/
structure SmoothDiskArc (γ:ℝ→ℂ):Prop where
  maps:MapsTo γ (Icc (0:ℝ) 1) D
  cont:ContinuousOn γ (Icc (0:ℝ) 1)
  diff:DifferentiableOn ℝ γ (Ioo (0:ℝ) 1)
  deriv_cont:ContinuousOn (deriv γ) (Icc (0:ℝ) 1)

def speed (γ:ℝ→ℂ)(t:ℝ):ℝ:=lam D (γ t)*‖deriv γ t‖
def arcLength (γ:ℝ→ℂ):ℝ:=∫ t in (0:ℝ)..1,speed γ t

theorem speed_cont {γ:ℝ→ℂ}(h:SmoothDiskArc γ):ContinuousOn (speed γ) (Icc 0 1):=by
  have he:EqOn (fun t=>lam D (γ t)) (fun t=>2/(1-‖γ t‖^2)) (Icc (0:ℝ) 1):=
    fun t ht=>lam_disk (h.maps ht)
  have hN:∀t∈Icc (0:ℝ) 1,1-‖γ t‖^2≠0:=by
    intro t ht
    have H:=mem_ball_zero_iff.1 (h.maps ht)
    exact ne_of_gt (by nlinarith [norm_nonneg (γ t)])
  have hC:ContinuousOn (fun t=>2/(1-‖γ t‖^2)) (Icc (0:ℝ) 1):=
    continuousOn_const.div (continuousOn_const.sub (h.cont.norm.pow 2)) hN
  exact (hC.congr he).mul h.deriv_cont.norm

theorem actual_arc_ball_cover {γ:ℝ→ℂ}(h:SmoothDiskArc γ)
    {L:ℝ}(hL:0<L)(hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃N:ℕ,(N:ℝ)≤20*L*arcLength γ+1∧∃z:Fin N→ℂ,
      (∀i,z i∈D)∧∀t∈Icc (0:ℝ) 1,∃i,γ t∈innerBall (z i):=by
  let H:ℝ→ℝ:=fun t=>∫s in (0:ℝ)..t,speed γ s
  have hInt:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,IntervalIntegrable (speed γ) volume s t:=by
    intro s hs t ht
    have hSub:uIcc s t⊆Icc (0:ℝ) 1:=uIcc_subset_Icc hs ht
    exact ((speed_cont h).mono hSub).intervalIntegrable
  have hH:ContinuousOn H (Icc 0 1):=by
    have HH:=intervalIntegral.continuousOn_primitive_interval'
      (hInt 0 (by simp) 1 (by simp)) (show (0:ℝ)∈uIcc 0 1 from left_mem_uIcc)
    simpa [H,uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using HH
  have hZ:H 0=0:=by simp [H]
  have hDiff {s t:ℝ}(hs:s∈Icc (0:ℝ) 1)(ht:t∈Icc (0:ℝ) 1):
      H t-H s=∫u in s..t,speed γ u:=by
    dsimp [H]
    have H':=(intervalIntegral.integral_add_adjacent_intervals (hInt 0 (by simp) s hs) (hInt s hs t ht))
    linarith
  have hMono:MonotoneOn H (Icc 0 1):=by
    intro s hs t ht hst
    rw [←sub_nonneg,hDiff hs ht]
    exact intervalIntegral.integral_nonneg_of_forall hst (fun u=>mul_nonneg (lam_nonneg _ _) (norm_nonneg _))
  let δ:=1/(20*L)
  have hδ:0<δ:=by dsimp [δ];positivity
  have hSmall:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,|H t-H s|≤δ→γ t∈innerBall (γ s):=by
    intro s hs t ht hLen
    let f:ℝ→ℝ:=fun u=>discBump (γ s) (γ u)
    have fc:ContinuousOn f (Icc 0 1):=by
      dsimp [f,discBump]
      have hsC : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
      exact hsC.continuous.comp_continuousOn
        ((continuousOn_const.mul ((h.cont.sub continuousOn_const).norm.pow 2)).div_const _)
    have hDer(u:ℝ)(hu:u∈Ioo (0:ℝ) 1):
        DifferentiableAt ℝ f u∧‖deriv f u‖≤10*L*speed γ u:=by
      have hu' :u∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self hu
      have hd:HasDerivAt γ (deriv γ u) u:=(h.diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
      have HH:=discBump_deriv_bound hd (h.maps hs) (h.maps hu') hL.le hψ
      exact ⟨HH.1.differentiableAt,HH.2⟩
    have hTravel(u v:ℝ)(hu:u∈Icc (0:ℝ) 1)(hv:v∈Icc (0:ℝ) 1)(huv:u≤v):
        ‖f v-f u‖≤10*L*∫w in u..v,speed γ w:=by
      rw [←intervalIntegral.integral_const_mul]
      apply norm_sub_le_integral_of_norm_deriv_le_of_le huv
        (fc.mono (Icc_subset_Icc hu.1 hv.2)) ?_ ?_ ((hInt u hu v hv).const_mul _)
      · intro w hw
        exact (hDer w ⟨hu.1.trans_lt hw.1,hw.2.trans_le hv.2⟩).1.differentiableWithinAt
      · exact ae_of_all _ (fun w hw=>(hDer w ⟨hu.1.trans_lt hw.1,hw.2.trans_le hv.2⟩).2)
    have hF:‖f t-f s‖≤10*L*|H t-H s|:=by
      rcases le_total s t with hst|hts
      · have HH:=hTravel s t hs ht hst
        rw [abs_of_nonneg (sub_nonneg.mpr (hMono hs ht hst)),hDiff hs ht]
        exact HH
      · have HH:=hTravel t s ht hs hts
        rw [←hDiff ht hs] at HH
        rw [show f t-f s=-(f s-f t) by ring,norm_neg,abs_of_nonpos (sub_nonpos.mpr (hMono ht hs hts))]
        simpa [neg_sub] using HH
    have hf0:f s=0:=discBump_self _
    have hFhalf:‖f t‖≤1/2:=by
      rw [hf0,sub_zero] at hF
      refine hF.trans ((mul_le_mul_of_nonneg_left hLen (by positivity)).trans_eq ?_)
      dsimp [δ]
      field_simp [hL.ne'] <;> ring
    by_contra hn
    have he: f t=1:=discBump_one (h.maps hs) hn
    rw [he,norm_one] at hFhalf
    norm_num at hFhalf
  obtain ⟨N,hN,z,hz,hC⟩:=actual_coordinate_ball_cover h.maps hH hMono hZ hδ hSmall
  refine ⟨N,?_ ,z,hz,hC⟩
  refine hN.trans_eq ?_
  dsimp [H,δ,arcLength]
  field_simp [hL.ne'] <;> ring

end GeneralMultibrot.ActualDiskArcBallCover
