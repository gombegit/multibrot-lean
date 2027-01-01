/- Actual large-denominator capture on the literal final attachment
disk. This integrates uniform physical inverses, exact holomorphic
mark/ray motion, both Eq7.4 inclusions, and all-positive-mark Lem12.2. -/
module
public import GeneralMultibrot.UnboundedActualCaptureEq74Family
public import GeneralMultibrot.UnboundedActualCaptureBasedFamily
public import GeneralMultibrot.UnboundedActualCaptureLargeMarks
public import GeneralMultibrot.UnboundedActualCaptureLargeChain
public import GeneralMultibrot.UnboundedActualCaptureRadialChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.UnboundedActualCaptureEq74Family GeneralMultibrot.UnboundedActualCaptureBasedFamily
open GeneralMultibrot.UnboundedActualCaptureLargeMarks GeneralMultibrot.UnboundedActualCaptureLargeChain
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCaptureRadialChain GeneralMultibrot.UnboundedMovingActualPi
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedActualLargeRadialCapture
set_option maxHeartbeats 2500000

/-- Actual large case of physical capture. The input scale is furnished
by the previously verified fast marked-navigation theorem; no side
capture away from the center, no motion inclusion, and no terminal
mark avoidance are assumed. -/
theorem actual_uniform_large_radial_capture {Cξ a:ℝ}(hCξ:1≤Cξ)(ha:0<a)(m:ℕ):
    ∃rs B₀ K:ℝ,∃CE:ℕ,0<rs∧rs≤1/2∧1≤B₀∧32≤K∧1≤CE∧∀CE':ℕ,CE≤CE' → 
    ∀{d p k N j₀:ℕ}{D:Set ℂ}{Ψ Z B:ℂ → ℂ}(A:Basic d p k N D Ψ Z B)
    {η:ℂ}(hη:‖η‖=1){δ ε ρ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hηδ:δ≤‖η-1‖)
    (hε:0<ε)(hε1:ε≤1/2)(hεa:ε≤a*δ^2)(hρ:0<ρ)(hρrs:ρ≤rs/4)(hD:ball (0:ℂ) 1∪ball η ε⊆D)
    (L Bδ:ℝ),1≤L → Real.log (10*k)≤L → 2≤Bδ → 1/δ≤Bδ → Bδ^CE'≤(k:ℝ) → 
    (hy:a*δ^2/(2*(k:ℝ))≤1) → ∀ζ:ℂ,IsPrimitiveRoot ζ k → 
    (∀μ∈Pi 1 a η δ∩D,‖(cycleMultiplier d (Ψ μ) (B μ) p)⁻¹-ζ‖≤Cξ/k^2) → 
    (∀μ∈Pi 1 a η δ∩D,a*δ^2/k≤1-(‖cycleMultiplier d (Ψ μ) (B μ) p‖^k)⁻¹) → 
    (∃A₀:ℝ,1≤A₀∧L*A₀≤Bδ^m∧K*(L*A₀)≤k∧
      ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) (Z 0)) (contactLabels d p (Ψ 0) (B 0)) (A₀/B₀)) → 
    (∀μ∈Pi 1 a η δ∩D,∃A₀:ℝ,1≤A₀∧L*A₀≤Bδ^m∧K*(L*A₀)≤k∧
      ScaleAt d k p (Ψ μ) (cycleSet d (p*k) (Ψ μ) (Z μ)) (contactLabels d p (Ψ μ) (B μ)) A₀) → 
    (Pbase:ℤ → ℂ → ℂ) → (∀i,Pbase (i+p)=Pbase i) → 
      (∀i,Based (cycleSet d (p*k) (Ψ 0) (Z 0))ᶜ (contactLabels d p (Ψ 0) (B 0) i) (Pbase i)) → 
    ∀aL:ℝ,Bδ^CE'≤aL → 2*(Bδ*Bδ^CE')^CE'<(k:ℝ) → 2*(Bδ*(Bδ*aL)^CE')^CE'<(k:ℝ) → 
    (∃A₀:ℝ,0<A₀∧A₀/k≤1/32∧200000000*A₀≤aL∧(448*Real.log (16/ε))^2≤aL∧
      ScaleAt d k p (Ψ (((1-ε/16:ℝ):ℂ)*η))
        (cycleSet d (p*k) (Ψ (((1-ε/16:ℝ):ℂ)*η)) (Z (((1-ε/16:ℝ):ℂ)*η)))
        (contactLabels d p (Ψ (((1-ε/16:ℝ):ℂ)*η)) (B (((1-ε/16:ℝ):ℂ)*η))) A₀) → 
    ∀θ:Bool → ℝ,(∀σ,phaseAngle (θ σ)^(d^(p*k))=phaseAngle (θ σ)) → 
    (∀I:ℂ → ℂ,DiskAt d (p*k) k (Ψ 0) (B 0) (Pbase 0) I (Bδ^CE') (1-a*δ^2/(2*k)) → 
      Captures (criticalIter d (Ψ 0))^[p*k] (p*k) (B 0) (fun σ t=>A.Y θ σ t 0)
        (Pbase 0 '' Dk k ((Bδ*Bδ^CE')^CE')) j₀ (gOf k (Pbase 0) I (Bδ^CE'))) → 
    (∀M:ℕ,(M:ℝ)≤1+8/ρ*Real.log (16/ε) → 
      j₀+(M+1)*⌈4*(Bδ*Bδ^CE')^CE'/(a*δ^2)⌉₊+⌈4*(Bδ*(Bδ*aL)^CE')^CE'/(a*δ^2)⌉₊≤N) → 
    ∃J:ℕ,J≤N∧∃U:ℂ → Set ℂ,∃g:ℂ → ℂ → ℂ,
      ∀μ∈last η ε '' ball (0:ℂ) 1,
        (∀l:ℕ,1≤l → l≤N*(p*k) → criticalOrbit d (Ψ μ) l∉U μ)∧
        Captures (criticalIter d (Ψ μ))^[p*k] (p*k) (B μ) (fun σ t=>A.Y θ σ t μ) (U μ) J (g μ):=by
  obtain ⟨rs,B₀,K,CE₁,hrs,hrs1,hB₀,hK,hCE₁,hM⟩:=actual_uniform_capture_eq74_family hCξ m
  obtain ⟨CE₂,hCE₂,hDisk⟩:=actual_disk_family_from_scale hCξ ha m
  let CE:=max CE₁ CE₂
  refine ⟨rs,B₀,K,CE,hrs,hrs1,hB₀,hK,hCE₁.trans (le_max_left _ _),?_⟩
  intro CE' hCE' d p k N j₀ D Ψ Z B A η hη δ ε ρ hδ hδ1 hηδ hε hε1 hεa hρ hρrs hD L Bδ hL hlog hBδ hδB hk hy ζ hζ hOld hDef hInit hSc Pbase hPer hBase aL haL hkBig hkLarge hAL θ hθ hSeed hBound
  obtain ⟨M,hMCount,hφ,hφD,hφne,hHalf,hTime,hLink,hZero,hLast⟩:=
    actual_radial_chain (m:=1) (by norm_num) hη ha hδ hδ1
      (fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ) hε (by linarith) hεa hrs hrs1 hρ hρrs
  let φ:=step η rs ρ ε M
  let sEnd:=timeAt η rs ρ ε M
  let T:=Pi 1 a η δ∩D
  have hφD':∀i,MapsTo (φ i) (ball 0 1) D:=fun i s hs=>hD (hφD i s hs)
  have hHalf':∀i,MapsTo (φ i) (ball 0 (1/2)) T:=fun i s hs=>⟨hHalf i s hs,hφD' i (ball_subset_ball (by norm_num) hs)⟩
  have hZero':φ 0 0=0:=by unfold φ;rw [hZero];simp
  have h0:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have h0T:(0:ℂ)∈T:=hZero' ▸ hHalf' 0 h0
  obtain ⟨P,I,hP0,hP,hI⟩:=hDisk CE' ((le_max_right _ _).trans hCE') A (T:=T) inter_subset_right
    hBδ hδ hδB hL hlog hk ζ hζ hOld hDef
    (fun μ hμ=>by obtain ⟨A₀,hA₀,hB,hK,hS⟩:=hSc μ hμ;exact ⟨A₀,hA₀,by linarith [hB],hS⟩)
    Pbase hPer hBase
  obtain ⟨H,hHα,hHY,hHZ,hImage⟩:=hM CE' ((le_max_left _ _).trans hCE') A (T:=T) inter_subset_right
    (φ:=φ) (fun i=>(hφ i).differentiableOn) hφD' hHalf' hZero hφne
    L Bδ hL hlog hBδ ζ hζ hOld hInit hSc P hP θ
  have hLabel:∀μ,contactLabels d p (Ψ μ) (B μ) 0=B μ:=by intro μ;unfold contactLabels;simp [GeneralMultibrot.UnboundedCenterIntegerIndex.idx,orbitPoint]
  have hD0:DiskAt d (p*k) k (Ψ 0) (B 0) (Pbase 0) (I 0 0) (Bδ^CE') (1-a*δ^2/(2*k)):=by
    simpa only [hP0,hLabel] using hI 0 h0T 0
  have hSeed':Captures (criticalIter d (Ψ 0))^[p*k] (p*k) (B 0) (fun σ t=>A.Y θ σ t 0)
      (P 0 0 '' Dk k ((Bδ*Bδ^CE')^CE')) j₀ (gOf k (P 0 0) (I 0 0) (Bδ^CE')):=by
    rw [hP0];exact hSeed _ hD0
  let μs:=φ (M+1) 0
  have hμs:μs=((1-ε/16:ℝ):ℂ)*η:=by unfold μs φ;rw [hLast];simp [lastWide]
  have hμsD:μs∈D:=(hHalf' (M+1) h0).2
  have hμsT:μs∈T:=hHalf' (M+1) h0
  have hμsInt:μs∈ball (0:ℂ) 1:=by
    rw [hμs,mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one];linarith
  have hμsNorm:‖μs‖=1-ε/16:=by rw [hμs,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one]
  obtain ⟨A₀,hA₀,hA₀k,hAL',hLog,hScale⟩:=hAL
  have hScale':ScaleAt d k p (Ψ μs) (cycleSet d (p*k) (Ψ μs) (Z μs)) (contactLabels d p (Ψ μs) (B μs)) A₀:=by rw [hμs];exact hScale
  have hLog':(448*Real.log (1/(1-‖μs‖)))^2≤aL:=by rw [hμsNorm,show 1-(1-ε/16)=ε/16 by ring,show 1/(ε/16)=16/ε by field_simp];exact hLog
  have hAvoid:∀l:ℕ,1≤l → l≤N*(p*k) → criticalOrbit d (Ψ μs) l∉P μs 0 '' Dk k aL:=by
    intro l hl hln ⟨v,hv,he⟩
    exact actual_large_marks_from_scale A hμsInt hA₀ hA₀k hScale' (P μs) (hP _ hμsD).1 (hP _ hμsD).2 hAL' hLog' 0 v hv l (by omega) he
  let J:=j₀+(M+1)*⌈4*(Bδ*Bδ^CE')^CE'/(a*δ^2)⌉₊+⌈4*(Bδ*(Bδ*aL)^CE')^CE'/(a*δ^2)⌉₊
  have hJN:J≤N:=hBound M hMCount
  have hFinal:=actual_large_capture_chain (c:=Ψ) (α:=B) (Y:=A.Y θ)
    (P:=fun μ=>P μ 0) (I:=fun μ=>I μ 0) (φ:=φ) (sEnd:=sEnd)
    (d:=d) (n:=p*k) (N:=N) (count:=M+1) (Ncrit:=N*(p*k))
    (by have:=A.hd;omega) (by have:=A.hk;omega) hTime hLink hZero' ha hδ (by linarith) (by have:=hCE₁.trans (le_max_left CE₁ CE₂);omega) hy aL haL hkBig hkLarge
    (fun i s hs=>by simpa only [hLabel] using hI (φ i s) (hHalf' i hs) 0)
    (fun i=>(A.ΨA.continuousOn.comp (hφ i).continuousOn (hφD' i)).mono (ball_subset_ball (by norm_num)))
    (fun i=>(A.BA.continuousOn.comp (hφ i).continuousOn (hφD' i)).mono (ball_subset_ball (by norm_num)))
    (fun i s hs=>(A.old_return (hφD' i (ball_subset_ball (by norm_num) hs))).2)
    (fun i σ t ht=>((A.y_diff θ σ ht.2).continuousOn.comp (hφ i).continuousOn (hφD' i)).mono (ball_subset_ball (by norm_num)))
    (fun i s hs=>A.rayAt θ hθ (hφD' i (ball_subset_ball (by norm_num) hs)))
    H
    (fun i s hs=>hHα i s (ball_subset_ball (by norm_num) hs))
    (fun i s hs σ t ht=>hHY i s (ball_subset_ball (by norm_num) hs) σ t ht.2)
    (fun i s hs x hx=>hImage i s hs 0 x hx)
    (fun s hs l hl hln=>hHZ (M+1) (by omega) s (ball_subset_ball (by norm_num) hs) l ⟨hl,hln⟩)
    hAvoid hSeed' (show J=J from rfl) hJN
  refine ⟨J,hJN,fun μ=>P μ 0 '' Dk k ((Bδ*aL)^CE'),fun μ=>gOf k (P μ 0) (I μ 0) (Bδ^CE'),?_⟩
  rintro μ ⟨t,ht,rfl⟩
  let s:ℂ:=t/2
  have hs:s∈ball (0:ℂ) (1/2):=by dsimp [s];rw [mem_ball_zero_iff,norm_div,show ‖(2:ℂ)‖=2 by norm_num];linarith [mem_ball_zero_iff.1 ht]
  have he:φ (M+1) s=last η ε t:=by
    unfold φ
    rw [hLast,lastWide_eq]
    have he:2*s=t:=by dsimp [s];ring
    rw [he]
  simpa only [he] using hFinal s hs

end GeneralMultibrot.UnboundedActualLargeRadialCapture
