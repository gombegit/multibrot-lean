/- Actual cyclic labels and finite critical-prefix avoidance, derived
from exact periodic marks on the physical conformal parameter chart. -/
module
public import GeneralMultibrot.UnboundedMovingStepData
public import GeneralMultibrot.ActualHyperbolicCycleRayMotion
public import GeneralMultibrot.UnboundedCenterIntegerIndex
public import GeneralMultibrot.UnboundedActualL41
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualOrbitHighRayMotion
open GeneralMultibrot.UnboundedCenterOmission
namespace GeneralMultibrot.UnboundedMovingOrbitTrack
set_option maxHeartbeats 1400000

def cycMark (d n:ℕ)(c z:ℂ→ℂ)(i:ℤ)(t:ℂ):ℂ:=orbitPoint d (c t) (z t) (idx n i)

lemma cycMark_zero {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}:cycMark d n c z 0 t=z t:=by simp [cycMark,idx,orbitPoint]

lemma cycMark_period {d n:ℕ}(hn:0<n)(c z:ℂ→ℂ)(i:ℤ):cycMark d n c z (i+n)=cycMark d n c z i:=by
  funext t;unfold cycMark;rw [idx_period hn]

lemma cycMark_forward {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}(h:ExactPeriodicPoint d (c t) (z t) n)(i:ℤ):
    criticalIter d (c t) (cycMark d n c z i t)=cycMark d n c z (i+1) t:=by
  unfold cycMark
  rw [show (i+1:ℤ)=i+(1:ℕ) by norm_num,idx_add_nat h.1,←orbitPoint_mod_period h.periodic (idx n i+1),orbitPoint_succ]
  rfl

lemma cycMark_distinct {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}(h:ExactPeriodicPoint d (c t) (z t) n){i j:ℤ}
    (he:cycMark d n c z i t=cycMark d n c z j t):idx n i=idx n j:=by
  have hinj:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d (c t)) (x:=z t)
  rw [h.2] at hinj
  exact hinj (idx_lt h.1 i) (idx_lt h.1 j) he

lemma cycMark_exact {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}(h:ExactPeriodicPoint d (c t) (z t) n)(i:ℤ):
    ExactPeriodicPoint d (c t) (cycMark d n c z i t) n:=exact_periodic_shift h _

lemma cycMark_normMult {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}(h:ExactPeriodicPoint d (c t) (z t) n)(i:ℤ):
    cycleMultiplier d (c t) (cycMark d n c z i t) n=cycleMultiplier d (c t) (z t) n:=
  cycleMultiplier_periodic_shift h.periodic _

lemma cycMark_finset {d n:ℕ}{c z:ℂ→ℂ}{t:ℂ}(h:ExactPeriodicPoint d (c t) (z t) n):
    ∃ W:Finset ℂ,(W:Set ℂ)=range (fun i=>cycMark d n c z i t)∧W.card=n:=by
  classical
  let W:Finset ℂ:=(Finset.range n).image (fun j=>orbitPoint d (c t) (z t) j)
  have hW:(W:Set ℂ)=range fun i=>cycMark d n c z i t:=by
    ext a;constructor
    · intro ha
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.1 (show a∈W from ha)
      refine ⟨(j:ℤ),?_⟩
      change orbitPoint d (c t) (z t) (((j:ℤ)%(n:ℤ)).toNat)=orbitPoint d (c t) (z t) j
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (Finset.mem_range.1 hj)),Int.toNat_natCast]
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.2 ⟨idx n i,Finset.mem_range.2 (idx_lt h.1 i),rfl⟩
  have hinj:InjOn (fun j=>orbitPoint d (c t) (z t) j) (Finset.range n:Set ℕ):=by
    have hinj:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d (c t)) (x:=z t)
    rw [h.2] at hinj
    exact hinj.mono (fun i hi=>Finset.mem_range.1 hi)
  exact ⟨W,hW,by rw [show W=(Finset.range n).image _ by rfl,Finset.card_image_of_injOn hinj,Finset.card_range]⟩

lemma cycMark_disjoint {d p n:ℕ}{c z b:ℂ→ℂ}{t:ℂ}(hW:ExactPeriodicPoint d (c t) (z t) n)
    (hB:ExactPeriodicPoint d (c t) (b t) p)(hne:p≠n)(i j:ℤ):
    cycMark d n c z i t≠cycMark d p c b j t:=by
  intro he
  have h1:=cycMark_exact hW i
  have h2:=cycMark_exact hB j
  rw [he] at h1
  exact hne (h2.2.symm.trans h1.2)

/-- The complete physical labeling is a genuine Track for each step. -/
theorem actual_orbit_track {d p k:ℕ}(hd:2≤d)(hp:0<p)(hk:2≤k){c z b:ℂ→ℂ}
    (hc:DifferentiableOn ℂ c (ball 0 1))(hz:DifferentiableOn ℂ z (ball 0 1))(hb:DifferentiableOn ℂ b (ball 0 1))
    (hW:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c t) (z t) (p*k))
    (hB:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c t) (b t) p):
    Track d k p c (cycMark d (p*k) c z) (cycMark d p c b):=by
  refine ⟨hd,hk,hp,hc,fun i=>moving_marked_orbit_holo hc hz _,fun i=>moving_marked_orbit_holo hc hb _,?_,?_,?_,?_,?_⟩
  · intro i j t ht he
    have e:=cycMark_distinct (i:=i) (j:=j) (hW t ht) he
    funext u;unfold cycMark;rw [e]
  · intro i j t ht he
    have e:=cycMark_distinct (i:=i) (j:=j) (hB t ht) he
    funext u;unfold cycMark;rw [e]
  · intro t ht v hv
    obtain ⟨i,rfl⟩:=hv
    exact ⟨i+1,(cycMark_forward (hW t ht) i).symm⟩
  · exact fun t ht i=>cycMark_forward (hB t ht) i
  · exact fun i j t ht=>cycMark_disjoint (hW t ht) (hB t ht) (by nlinarith) i j

lemma critical_prefix_avoids_periodic {d n p:ℕ}{c x:ℂ}
    (hN:0<n)(hp:0<p)(hpN:p≤n)(hx:PeriodicPointOfPeriod d c x p)
    (hInj:InjOn (fun l:ℕ=>criticalOrbit d c l) (Iic (2*n)))
    {l:ℕ}(hl:l≤n)(hl0:1≤l):criticalOrbit d c l≠x:=by
  intro he
  have heq:criticalOrbit d c (p+l)=criticalOrbit d c l:=by
    rw [criticalOrbit,iterate_add_apply,←criticalOrbit,he]
    exact hx.2
  have h1:=hInj (show p+l≤2*n by omega) (show l≤2*n by omega) heq
  omega

/-- No repeat of the positive critical prefix against either cycle,
proved directly from actual L4.1 in the physical chart. -/
theorem actual_orbit_free_prefix {d p k:ℕ}(hp:0<p)(hk:2≤k){c z b:ℂ→ℂ}
    (hW:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c t) (z t) (p*k))
    (hB:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c t) (b t) p)
    (hInj:∀t∈ball (0:ℂ) 1,InjOn (fun l:ℕ=>criticalOrbit d (c t) l) (Iic (2*(p*k)))):
    FreePrefix d k p c (cycMark d (p*k) c z) (cycMark d p c b):=by
  have hpN:p≤p*k:=Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨fun t ht=>(hInj t ht).mono (fun l hl=>show l≤2*(p*k) from by have h:=hl.2;rw [mul_comm k p] at h;omega),?_,?_⟩
  · intro t ht l hl i
    exact critical_prefix_avoids_periodic (by positivity) (by positivity) le_rfl (cycMark_exact (hW t ht) i).periodic
      (hInj t ht) (by simpa [mul_comm k p] using hl.2) hl.1
  · intro t ht l hl i
    exact critical_prefix_avoids_periodic (by positivity) hp hpN (cycMark_exact (hB t ht) i).periodic
      (hInj t ht) (by simpa [mul_comm k p] using hl.2) hl.1

/-- At the actual center the old critical-prefix labels belong to the
new cycle and its moving attracting branch is normalized exactly. -/
theorem actual_initial_attracting_branch {d n:ℕ}(hd:2≤d){c:ℂ}(A:HyperbolicMultiplierChart d n c):
    ∃ Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 0 1)∧Z 0=0∧∀w∈ball (0:ℂ) 1,
      ExactPeriodicPoint d (A.ψ w) (Z w) n∧cycleMultiplier d (A.ψ w) (Z w) n=w^(d-1):=by
  have h0:ExactPeriodicPoint d (A.ψ 0) 0 n:=by rw [A.ψ_zero];exact A.center_exact
  obtain ⟨Z,hZ,hZ0,hPer⟩:=actual_periodic_branch_on_component_chart hd A (mem_ball_self one_pos) h0
  let M:=fun w=>cycleMultiplier d (A.ψ w) (Z w) n
  have hM:AnalyticOnNhd ℂ M (ball 0 1):=fun w hw=> (analyticAt_cycleMultiplier_joint d n (A.ψ w,Z w)).comp_of_eq ((A.ψ_analytic w hw).prod (hZ w hw)) rfl
  have hM0:M 0=0:=by unfold M;rw [A.ψ_zero,hZ0];exact A.center_exact.multiplier_zero hd
  have hSmall:∀ᶠ w in 𝓝 (0:ℂ),‖M w‖<1:=by
    have hh:=((hM 0 (mem_ball_self one_pos)).continuousAt.norm).tendsto.eventually (Iio_mem_nhds (show ‖M 0‖<1 by rw [hM0,norm_zero];norm_num))
    exact hh
  have hLoc:M=ᶠ[𝓝 (0:ℂ)] (fun w=>w^(d-1)):=by
    filter_upwards [hSmall,isOpen_ball.eventually_mem (mem_ball_self one_pos)] with w hw hD
    exact (attractingMultiplier_eq_of_exact_attracting hd (hPer w hD) hw).symm.trans (A.normalize w hD)
  have hEq:=hM.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_id.pow _) isPreconnected_ball (mem_ball_self one_pos) hLoc
  exact ⟨Z,hZ,hZ0,fun w hw=>⟨hPer w hw,hEq hw⟩⟩

end GeneralMultibrot.UnboundedMovingOrbitTrack
