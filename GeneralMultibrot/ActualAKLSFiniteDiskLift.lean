/- Actual repeated marked-disk QC lifts along arbitrarily many normalized
degree-d returns, without multiplying dilatation bounds at each level. -/
module
public import GeneralMultibrot.ActualAKLSPrescribedDiskLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualAKLSPrescribedDiskLift
open GeneralMultibrot.UnboundedA2
open GeneralMultibrot.ActualAKLSBlaschkeFamily GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSClosedPick GeneralMultibrot.ActualAKLSQCLocalDistortion
namespace GeneralMultibrot.ActualAKLSFiniteDiskLift
set_option maxHeartbeats 3000000

lemma actual_Blaschke_maps_sphere {d:ℕ}(hd:0 < d){p:ℝ}(hp:p < 1)(i:ReturnParams p):
    MapsTo (markedBlaschke d i.1.1 i.1.2) (sphere (0:ℂ) 1) (sphere 0 1):=by
  intro z hz
  have hui:‖i.1.1‖ < 1:=(familyParam_critical_norm i).trans_lt hp
  have hq:‖(Pick.φ i.1.1 z)^d‖=1:=by
    rw [norm_pow,Pick_norm_eq_one_circle hui (mem_sphere_zero_iff_norm.1 hz),one_pow]
  have ha:‖(-i.1.1)^d‖ < 1:=by
    rw [norm_pow,norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) hui hd.ne'
  apply mem_sphere_zero_iff_norm.2
  unfold markedBlaschke
  rw [norm_mul,norm_pow,familyParam_unit p i,one_pow,one_mul,
    Pick_norm_eq_one_circle ha hq]

/-- Genuine finite chains of prescribed boundary maps have comparisons at
every finite terminal level, with one cutoff radius and the same disk-local
dilatation K. No bound on the number of returns is needed. -/
theorem actual_uniform_finite_prescribed_disk_lifts {d:ℕ}(hd:2 ≤ d)
    {p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ∃r∈Ioo (0:ℝ) 1,∃Δ ≥ 1,∀K ≥ Δ^2,
    ∀(i j:ℕ→ReturnParams p)(h:ℕ→ℂ→ℂ)(N:ℕ),
    (∀n≤N,ContinuousOn (h n) (sphere (0:ℂ) 1))→
    (∀n≤N,MapsTo (h n) (sphere (0:ℂ) 1) (sphere 0 1))→
    (∀n<N,∀z∈sphere (0:ℂ) 1,
      markedBlaschke d (j n).1.1 (j n).1.2 (h (n+1) z)=
        h n (markedBlaschke d (i n).1.1 (i n).1.2 z))→
    (∃H:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H b∧BijOn H (ball (0:ℂ) 1) (ball 0 1)∧
      (∀z:ℂ,‖z‖ ≤ r→H z=z)∧DiskDistortion H K∧EqOn H (h 0) (sphere (0:ℂ) 1))→
    ∀n≤N,∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧BijOn G (ball (0:ℂ) 1) (ball 0 1)∧
      (∀z:ℂ,‖z‖ ≤ r→G z=z)∧DiskDistortion G K∧EqOn G (h n) (sphere (0:ℂ) 1):=by
  obtain ⟨r,hr,Δ,hΔ,hLift⟩:=actual_uniform_prescribed_disk_lift hd hp hp₁
  refine ⟨r,hr,Δ,hΔ,?_⟩
  intro K hK i j h N hhc hhM hhRel hSeed n hn
  induction n with
  | zero => exact hSeed
  | succ n ih =>
    obtain ⟨H,b,hH,hHD,hHfix,hHdist,hHe⟩:=ih (by omega)
    apply hLift K hK (i n) (j n) hH hHD hHfix hHdist (hhc _ hn) (hhM _ hn)
    intro z hz
    rw [hhRel n (by omega) z hz,hHe (actual_Blaschke_maps_sphere (by omega:d>0) hp₁ (i n) hz)]

end GeneralMultibrot.ActualAKLSFiniteDiskLift
