/- Actual §7.4 for the entire physical radial capture family. These
motions simultaneously carry the true finite-depth sides and actual
marked cycles; initial critical splitting is treated separately. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedMovingStepEq74
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedMovingStepEq74
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingOrbitTrack
open GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.Slod GeneralMultibrot.UnboundedMovingUnitCapLabels
namespace GeneralMultibrot.UnboundedActualCaptureEq74Family
set_option maxHeartbeats 2100000

theorem actual_uniform_capture_eq74_family {Cξ:ℝ}(hCξ:1≤Cξ)(m:ℕ):
    ∃ r B₀ K:ℝ,∃ CE:ℕ,0<r∧r≤1/2∧1≤B₀∧32≤K∧1≤CE∧∀CE':ℕ,CE≤CE' → 
    ∀{d p k N:ℕ}{D T:Set ℂ}{Ψ Z B:ℂ → ℂ}(A:Basic d p k N D Ψ Z B)(hTD:T⊆D)
      {φ:ℕ → ℂ → ℂ}(hφ:∀i,DifferentiableOn ℂ (φ i) (ball 0 1))
      (hφD:∀i,MapsTo (φ i) (ball 0 1) D)(hHalf:∀i,MapsTo (φ i) (ball 0 (1/2)) T)
      (hφ0:φ 0=(fun s=>(r:ℂ)*s))(hφne:∀i,i≠0 → ∀s∈ball (0:ℂ) 1,φ i s≠0)
      (L Bδ:ℝ),1≤L → Real.log (10*k)≤L → 2≤Bδ → 
      ∀ζ:ℂ,IsPrimitiveRoot ζ k → (∀μ∈T,‖(cycleMultiplier d (Ψ μ) (B μ) p)⁻¹-ζ‖≤Cξ/k^2) → 
      (∃a:ℝ,1≤a∧L*a≤Bδ^m∧K*(L*a)≤k∧
        ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) (Z 0)) (contactLabels d p (Ψ 0) (B 0)) (a/B₀)) → 
      (∀μ∈T,∃a:ℝ,1≤a∧L*a≤Bδ^m∧K*(L*a)≤k∧
        ScaleAt d k p (Ψ μ) (cycleSet d (p*k) (Ψ μ) (Z μ)) (contactLabels d p (Ψ μ) (B μ)) a) → 
      ∀P:ℂ → ℤ → ℂ → ℂ,(∀μ∈D,(∀i,P μ (i+p)=P μ i)∧
        ∀i,Based (cycleSet d (p*k) (Ψ μ) (Z μ))ᶜ (contactLabels d p (Ψ μ) (B μ) i) (P μ i)) → 
      ∀θ:Bool → ℝ,∃ M:ℕ → Motion,
        (∀i s,s∈ball (0:ℂ) 1 → (M i).H s (B (φ i 0))=B (φ i s))∧
        (∀i s,s∈ball (0:ℂ) 1 → ∀σ (t:ℝ),t≤((N+2)*(p*k):ℕ) → (M i).H s (A.Y θ σ t (φ i 0))=A.Y θ σ t (φ i s))∧
        (∀i,i≠0 → ∀s∈ball (0:ℂ) 1,∀l∈Icc 1 (N*(p*k)),(M i).H s (criticalOrbit d (Ψ (φ i 0)) l)=criticalOrbit d (Ψ (φ i s)) l)∧
        ∀i s,s∈ball (0:ℂ) (1/2) → ∀(j:ℤ)(x:ℝ),1≤x → 
          MapsTo ((M i).H s) (P (φ i 0) j '' ball 0 (1-(Bδ*x)^CE'/k)) (P (φ i s) j '' ball 0 (1-x/k))∧
          MapsTo ((M i).H s).symm (P (φ i s) j '' ball 0 (1-(Bδ*x)^CE'/k)) (P (φ i 0) j '' ball 0 (1-x/k)):=by
  obtain ⟨K₁,CE₁,hK₁,hCE₁,hOrd⟩:=actual_ordinary_eq74 hCξ m
  obtain ⟨r,B₀,K₂,CE₂,hr,hr1,hB₀,hK₂,hCE₂,hInit⟩:=actual_initial_eq74 hCξ m
  let K:=max K₁ K₂
  let CE:=max CE₁ CE₂
  refine ⟨r,B₀,K,CE,hr,hr1,hB₀,hK₁.trans (le_max_left _ _),hCE₁.trans (le_max_left _ _),?_⟩
  intro CE' hCE' d p k N D T Ψ Z B A hTD φ hφ hφD hHalf hφ0 hφne L Bδ hL hlog hBδ ζ hζ hOld hInitSc hSc P hP θ
  classical
  have h0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have h00:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have hZero:φ 0 0=0:=by rw [hφ0];simp
  have h0T:(0:ℂ)∈T:=hZero ▸ hHalf 0 h00
  have hMove:∀i:ℕ,∃H:Motion,
      (∀s∈ball (0:ℂ) 1,∀j:ℤ,H.H s (cycMark d (p*k) (Ψ∘φ i) (Z∘φ i) j 0)=cycMark d (p*k) (Ψ∘φ i) (Z∘φ i) j s)∧
      (∀s∈ball (0:ℂ) 1,∀j:ℤ,H.H s (cycMark d p (Ψ∘φ i) (B∘φ i) j 0)=cycMark d p (Ψ∘φ i) (B∘φ i) j s)∧
      (∀s∈ball (0:ℂ) 1,∀l∈Icc 1 (if i=0 then 0 else N*(p*k)),H.H s (criticalOrbit d (Ψ (φ i 0)) l)=criticalOrbit d (Ψ (φ i s)) l)∧
      ∀s∈ball (0:ℂ) 1,∀σ (t:ℝ),t≤((N+2)*(p*k):ℕ) → H.H s (A.Y θ σ t (φ i 0))=A.Y θ σ t (φ i s):=by
    intro i
    apply A.capture_motion (hφ i) (hφD i)
    · split_ifs <;> omega
    · by_cases hi:i=0
      · left;simp [hi]
      · right;exact hφne i hi
  choose M hM using hMove
  refine ⟨M,?_,fun i s hs σ t ht=>(hM i).2.2.2 s hs σ t ht,?_,?_⟩
  · intro i s hs
    simpa only [cycMark_zero,Function.comp_apply] using (hM i).2.1 s hs 0
  · intro i hi s hs l hl
    exact (hM i).2.2.1 s hs l (by simpa only [if_neg hi] using hl)
  · intro i s hs j x hx
    have hsNorm:= (mem_ball_zero_iff.1 hs).le
    have hCEOrd:CE₁≤CE':=(le_max_left _ _).trans hCE'
    have hCEInit:CE₂≤CE':=(le_max_right _ _).trans hCE'
    have hDom0:φ i 0∈D:=hφD i h0
    have hDoms:φ i s∈D:=hφD i (ball_subset_ball (by norm_num) hs)
    by_cases hi:i=0
    · subst i
      let w:=cycMark d (p*k) Ψ Z
      let a:=cycMark d p Ψ B
      have T0:Track d k p Ψ w a:=actual_orbit_track A.hd A.hp A.hk
        (A.ΨA.differentiableOn.mono A.dom0) (A.ZA.differentiableOn.mono A.dom0) (A.BA.differentiableOn.mono A.dom0)
        (fun t ht=>(A.ZP t (A.dom0 ht)).1) (fun t ht=>A.BP t (A.dom0 ht))
      obtain ⟨W,hW,hCard⟩:=cycMark_finset (A.ZP 0 (A.dom0 h0)).1
      have hWSet:(W:Set ℂ)=cycleSet d (p*k) (Ψ 0) (Z 0):=hW
      have hCard2:2≤W.card:=by rw [hCard];nlinarith [A.hp,A.hk]
      have hMark0:∀l∈Icc 1 (k*p),criticalOrbit d (Ψ 0) l∈(W:Set ℂ):=by
        intro l hl
        rw [hWSet,GeneralMultibrot.UnboundedMovingCycleMatching.cycleSet_range (A.ZP 0 (A.dom0 h0)).1.periodic,A.Z0]
        exact ⟨l,rfl⟩
      have hAvoid0:∀t∈ball (0:ℂ) 1,t≠0 → ∀l∈Icc 1 (k*p),∀i,criticalOrbit d (Ψ t) l≠w i t:=by
        intro t ht ht0 l hl i
        have hP:PeriodicPointOfPeriod d (Ψ t) (w i t) (p*k):=(cycMark_exact (A.ZP t (A.dom0 ht)).1 i).periodic
        apply prefix_avoids_periodic A.hn hP (A.noRepeat t (A.dom0 ht) ht0)
        have hh:l≤p*k:=by simpa [Nat.mul_comm] using hl.2
        exact (Nat.add_le_add_right hh _).trans (by rw [←two_mul];exact Nat.mul_le_mul_right _ (by have:=A.hN;omega))
      obtain ⟨a₀,ha₀,haBud,haK,haSc⟩:=hInitSc
      have hOld0:∀i,‖(deriv (criticalIter d (Ψ 0))^[p] (a i 0))⁻¹-ζ‖≤Cξ/k^2:=by
        intro i
        rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (A.BP 0 (A.dom0 h0))]
        exact hOld 0 h0T
      have hSc0:ScaleAt d k p (Ψ 0) (W:Set ℂ) (fun i=>a i 0) (a₀/B₀):=by rw [hWSet];exact haSc
      have hP₀:∀i,Based (W:Set ℂ)ᶜ (a i 0) (P 0 i):=by rw [hWSet];exact (hP 0 (A.dom0 h0)).2
      have hQ:∀i,Based (range fun j=>w j ((r:ℂ)*s))ᶜ (a i ((r:ℂ)*s)) (P (φ 0 s) i):=by
        have h:= (hP (φ 0 s) hDoms).2
        rw [hφ0] at h ⊢
        exact h
      have hwM:∀t∈ball (0:ℂ) 1,∀i,(M 0).H t (w i 0)=w i ((r:ℂ)*t):=by
        have h:=(hM 0).1
        rw [hφ0] at h
        simpa only [w,cycMark,Function.comp_apply,mul_zero] using h
      have haM:∀t∈ball (0:ℂ) 1,∀i,(M 0).H t (a i 0)=a i ((r:ℂ)*t):=by
        have h:=(hM 0).2.1
        rw [hφ0] at h
        simpa only [a,cycMark,Function.comp_apply,mul_zero] using h
      have hkB:K₂*(L*a₀)≤k:=(mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans haK
      have hResult:=hInit CE' hCEInit T0 hCard2 hW (cycMark_period A.hp Ψ B) hMark0 hAvoid0 s hsNorm a₀ L Bδ ha₀ hL hlog hBδ haBud hkB
        ζ hζ hOld0 hSc0 (P 0) (P (φ 0 s)) (hP 0 (A.dom0 h0)).1 hP₀ (hP _ hDoms).1 hQ (M 0) hwM haM j x hx
      simpa only [hZero] using hResult
    · let c':ℂ → ℂ:=Ψ∘φ i
      let w:=cycMark d (p*k) c' (Z∘φ i)
      let a:=cycMark d p c' (B∘φ i)
      have T1:=A.track (hφ i) (hφD i)
      have F:=A.track_free (hφD i) (hφne i hi)
      obtain ⟨W,hW,hCard⟩:=cycMark_finset (A.ZP _ hDom0).1
      have hWSet:(W:Set ℂ)=cycleSet d (p*k) (Ψ (φ i 0)) (Z (φ i 0)):=hW
      have hCard2:2≤W.card:=by rw [hCard];nlinarith [A.hp,A.hk]
      obtain ⟨a₀,ha₀,haBud,haK,haSc⟩:=hSc _ (hHalf i h00)
      have hSc0:ScaleAt d k p (c' 0) (W:Set ℂ) (fun i=>a i 0) a₀:=by rw [hWSet];exact haSc
      have hOld0:∀j,‖(deriv (criticalIter d (c' 0))^[p] (a j 0))⁻¹-ζ‖≤Cξ/k^2:=by
        intro j
        change ‖(deriv (criticalIter d (Ψ (φ i 0)))^[p] (cycMark d p Ψ B j (φ i 0)))⁻¹-ζ‖≤Cξ/k^2
        rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (A.BP _ hDom0)]
        exact hOld _ (hHalf i h00)
      have hP₀:∀j,Based (W:Set ℂ)ᶜ (a j 0) (P (φ i 0) j):=by rw [hWSet];exact (hP _ hDom0).2
      have hkB:K₁*(L*a₀)≤k:=(mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans haK
      exact hOrd CE' hCEOrd T1 F hCard2 hW (cycMark_period A.hp c' (B∘φ i)) s hsNorm a₀ L Bδ ha₀ hL hlog hBδ haBud hkB
        ζ hζ hOld0 hSc0 (P (φ i 0)) (P (φ i s)) (hP _ hDom0).1 hP₀ (hP _ hDoms).1 (hP _ hDoms).2
        (M i) (hM i).1 (hM i).2.1 j x hx

end GeneralMultibrot.UnboundedActualCaptureEq74Family
