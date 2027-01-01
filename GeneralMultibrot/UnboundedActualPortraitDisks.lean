/- Exact moving disk marks and genuine based covers for the ray entry proof. -/
module
public import GeneralMultibrot.UnboundedPortraitEntry
public import GeneralMultibrot.UnboundedActualVertexFromParent
public import GeneralMultibrot.ParamRayModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.UnboundedActualPortraitDisks
open UnboundedCuspTheory (CuspDegree Univ)
open UnboundedNearRoot UnboundedNearRoot.Cyc UnboundedActualCycLabels UnboundedActualVertexFromParent
open ParamRays ActualDynamicalBoettcher ActualLogRayDepth
variable [Deg : CuspDegree]
set_option maxHeartbeats 1600000

lemma idx_dvd_sub {n : ℕ} (hn : 0<n) (i : ℤ) : (n:ℤ)∣i-(idx n i:ℤ) := by
  apply Int.modEq_iff_dvd.1
  change ((idx n i:ℤ)%(n:ℤ))=i%(n:ℤ)
  rw [idx_cast hn,Int.emod_emod]

lemma mark_disk_analytic {d n : ℕ} {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (ball 0 1)) (hZ : AnalyticOnNhd ℂ Z (ball 0 1))
    (i : ℤ) : AnalyticOnNhd ℂ (mark d n C Z i) (ball 0 1) :=
  fun s hs=>AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>orbitPoint d v.1 v.2 (idx n i))
    (analyticAt_orbitPoint_joint d (idx n i) (C s,Z s)) ((hC s hs).prod (hZ s hs)) rfl

lemma actual_vertex_mark_eq {K Λ : ℝ} (Y : Visits.Sat K Λ) (V : Vert Y.toCyc)
    {p : ℕ} (hp : 0<p) (hSame : ∀ i j,Y.Same i j↔(p:ℤ)∣j-i)
    {C O : ℂ→ℂ} {s ζ : ℂ} (hs : s.re<Λ) (hC : C ζ=Y.c s)
    (hO : O ζ=V.α 0 s) (i : ℤ) :
    mark Deg.d p C O i ζ=V.α i s := by
  have he := V.iter_α hs 0 (idx p i)
  rw [zero_add] at he
  have hE := V.same _ _ ((hSame _ _).2 (idx_dvd_sub hp i))
  unfold mark
  rw [hC,hO]
  exact he.trans (congrFun hE s).symm

lemma actual_child_mark_eq {K Λ : ℝ} (Y : Visits.Sat K Λ)
    {C O : ℂ→ℂ} {s ζ : ℂ} (hs : s.re<Λ) (hC : C ζ=Y.c s)
    (hO : O ζ=Y.w 0 s) (i : ℤ) :
    mark Deg.d Y.n C O i ζ=Y.w i s := by
  have he := Y.iter_w hs 0 (idx Y.n i)
  rw [zero_add] at he
  have hE := Y.w_congr (idx_dvd_sub Y.n_pos i)
  unfold mark
  rw [hC,hO]
  exact he.trans (congrFun hE s).symm

/-- Every field of the ray-entry disk object follows from the genuine
analytic cycles and actual universal covering based at the old vertex. -/
theorem actual_portrait_disks {K Λ : ℝ} (X : Full K Λ)
    {p : ℕ} (hp : 0<p) (hpN : p<X.Y.n)
    (hSame : ∀ i j,X.Y.Same i j↔(p:ℤ)∣j-i)
    {c : ℂ} (A : HyperbolicMultiplierChart Deg.d X.Y.n c)
    {OW OB : ℂ→ℂ}
    (hOW : AnalyticOnNhd ℂ OW (ball 0 1)) (hOB : AnalyticOnNhd ℂ OB (ball 0 1))
    (hOWp : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (OW ζ) X.Y.n)
    (hOBp : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (OB ζ) p)
    (hC : ∀ J : ℝ,0<J→(sJ J).re<Λ→A.ψ (diskRad J)=X.Y.c (sJ J))
    (hW : ∀ J : ℝ,0<J→(sJ J).re<Λ→OW (diskRad J)=X.Y.w 0 (sJ J))
    (hB : ∀ J : ℝ,0<J→(sJ J).re<Λ→OB (diskRad J)=X.A.α 0 (sJ J))
    (hR : ∀ j t ζ,X.R.diskPt j t ζ=logRay Deg.d Deg.hd (A.ψ ζ) (dp (X.θ j) t))
    (cov : ℤ→ℂ→ℂ)
    (hCov : ∀ i,Univ (range fun j:ℤ=>mark Deg.d X.Y.n A.ψ OW j 0)ᶜ (cov i) ∧
      cov i 0=mark Deg.d p A.ψ OB i 0) :
    ∃ D : Disks X.sat,D.W=mark Deg.d X.Y.n A.ψ OW∧D.B=mark Deg.d p A.ψ OB∧D.cov=cov := by
  let W := mark Deg.d X.Y.n A.ψ OW
  let B := mark Deg.d p A.ψ OB
  have hWP : ∀ i ζ,ζ∈ball (0:ℂ) 1→ExactPeriodicPoint Deg.d (A.ψ ζ) (W i ζ) X.Y.n :=
    fun i ζ hζ=>mark_exact (hOWp ζ hζ) i
  have hBP : ∀ i ζ,ζ∈ball (0:ℂ) 1→ExactPeriodicPoint Deg.d (A.ψ ζ) (B i ζ) p :=
    fun i ζ hζ=>mark_exact (hOBp ζ hζ) i
  let D : Disks X.sat :=
    { W:=W,B:=B,cov:=cov,
      W_diff:=fun i=>(mark_disk_analytic A.ψ_analytic hOW i).differentiableOn,
      B_diff:=fun i=>(mark_disk_analytic A.ψ_analytic hOB i).differentiableOn,
      W_per:=fun i j hij=>by
        change (X.Y.n:ℤ)∣j-i at hij
        unfold W mark
        rw [idx_eq_of_dvd hij],
      W_ne:=fun i j h ζ hζ=>mark_ne (hOWp ζ hζ) h,
      B_same:=fun i j hij=>by unfold B mark;rw [idx_eq_of_dvd ((hSame i j).1 hij)],
      B_ne:=fun i j h ζ hζ=>mark_ne (hOBp ζ hζ) (fun hdv=>h ((hSame i j).2 hdv)),
      B_ne_W:=fun i j ζ hζ he=>by
        have h := (hBP i ζ hζ).2
        rw [he,(hWP j ζ hζ).2] at h
        omega,
      W_eq:=fun i J hJ hs=>actual_child_mark_eq X.Y hs (hC J hJ hs) (hW J hJ hs) i,
      B_eq:=fun i J hJ hs=>actual_vertex_mark_eq X.Y X.A hp hSame hs (hC J hJ hs) (hB J hJ hs) i,
      based:=hCov,
      esc:=fun j t i ζ hζ=>by
        change X.R.diskPt j t ζ≠W i ζ ∧ X.R.diskPt j t ζ≠B i ζ
        rw [hR]
        have hM := attracting_mem_multibrotSet Deg.hd (connectedComponentIn_subset _ _ (A.ψ_maps hζ))
        have hG : greenPotential Deg.d (A.ψ ζ) 0<(dp (X.θ j) t).re := by
          rw [greenPotential_zero_of_mem Deg.hd hM,dp_re]
          exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d from by have := Deg.hd;omega)) _
        exact ⟨(actual_bot (A.ψ ζ)).ne_of_bdd hG (periodicPoint_bounded_orbit (hWP i ζ hζ).periodic),
          (actual_bot (A.ψ ζ)).ne_of_bdd hG (periodicPoint_bounded_orbit (hBP i ζ hζ).periodic)⟩ }
  exact ⟨D,rfl,rfl,rfl⟩

end GeneralMultibrot.UnboundedActualPortraitDisks
