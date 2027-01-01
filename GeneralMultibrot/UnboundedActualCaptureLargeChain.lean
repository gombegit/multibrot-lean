/- Actual large-k capture chain, after constructing each genuine physical
moving disk and time map. Every capture uses the exact same polynomial
inverse branch, selected by its physical path. No abstract capture
transition premise. -/
module
public import GeneralMultibrot.UnboundedActualBasedCaptureStep
public import GeneralMultibrot.UnboundedActualRepeatedReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedActualBasedCaptureStep
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.UnboundedActualRepeatedReturn
open GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualCaptureLargeChain
set_option maxHeartbeats 2000000

/-- Complete physical chain composition for the large-denominator
capture. The explicit times are the source's ceil(4a/(c₈δ²)) turns.
The final radius obeys the inverse-motion exclusion of every marked
critical Ncrit. -/
theorem actual_large_capture_chain {d n k N count j₀ J₀:ℕ}(hd:0<d)(hk:0<k)
    {c α:ℂ → ℂ}{Y:Bool → ℝ → ℂ → ℂ}{P I:ℂ → ℂ → ℂ}{φ:ℕ → ℂ → ℂ}{sEnd:ℕ → ℂ}
    (hTime:∀i,sEnd i∈ball (0:ℂ) (1/2))
    (hLink:∀i,i<count → φ i (sEnd i)=φ (i+1) 0)(hZero:φ 0 0=0)
    {c₈ δ Bδ:ℝ}{CE:ℕ}(hc₈:0<c₈)(hδ:0<δ)(hB:1≤Bδ)(hCE:1≤CE)
    (hy:c₈*δ^2/(2*(k:ℝ))≤1)
    (aL:ℝ)(haL:Bδ^CE≤aL)
    (hkBig:2*(Bδ*Bδ^CE)^CE<(k:ℝ))
    (hkLarge:2*(Bδ*(Bδ*aL)^CE)^CE<(k:ℝ))
    (hD:∀i s,s∈ball (0:ℂ) (1/2) → DiskAt d n k (c (φ i s)) (α (φ i s)) (P (φ i s)) (I (φ i s)) (Bδ^CE) (1-c₈*δ^2/(2*k)))
    (hc:∀i,ContinuousOn (c∘φ i) (ball 0 (1/2)))
    (hα:∀i,ContinuousOn (α∘φ i) (ball 0 (1/2)))
    (hαF:∀i s,s∈ball (0:ℂ) (1/2) → (criticalIter d (c (φ i s)))^[n] (α (φ i s))=α (φ i s))
    (hY:∀i σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ) → ContinuousOn (Y σ t∘φ i) (ball 0 (1/2)))
    (hR:∀i s,s∈ball (0:ℂ) (1/2) → RaysAt d (c (φ i s)) n (fun σ t=>Y σ t (φ i s)) ((N+2)*n:ℕ))
    (M:ℕ → Motion)
    (hMα:∀i s,s∈ball (0:ℂ) (1/2) → (M i).H s (α (φ i 0))=α (φ i s))
    (hMY:∀i s,s∈ball (0:ℂ) (1/2) → ∀σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ) → (M i).H s (Y σ t (φ i 0))=Y σ t (φ i s))
    (hImage:∀i s,s∈ball (0:ℂ) (1/2) → ∀x:ℝ,1≤x → 
      MapsTo ((M i).H s) (P (φ i 0) '' Dk k ((Bδ*x)^CE)) (P (φ i s) '' Dk k x)∧
      MapsTo ((M i).H s).symm (P (φ i s) '' Dk k ((Bδ*x)^CE)) (P (φ i 0) '' Dk k x))
    {Ncrit:ℕ}
    (hMarks:∀s∈ball (0:ℂ) (1/2),∀l:ℕ,1≤l → l≤Ncrit  → 
      (M count).H s (criticalOrbit d (c (φ count 0)) l)=criticalOrbit d (c (φ count s)) l)
    (hAvoid:∀l:ℕ,1≤l → l≤Ncrit → criticalOrbit d (c (φ count 0)) l∉P (φ count 0) '' Dk k aL)
    (hSeed:Captures (criticalIter d (c 0))^[n] n (α 0) (fun σ t=>Y σ t 0)
      (P 0 '' Dk k ((Bδ*Bδ^CE)^CE)) j₀ (gOf k (P 0) (I 0) (Bδ^CE)))
    (hJ:J₀=j₀+count*⌈4*(Bδ*Bδ^CE)^CE/(c₈*δ^2)⌉₊+⌈4*(Bδ*(Bδ*aL)^CE)^CE/(c₈*δ^2)⌉₊)(hJN:J₀≤N):
    ∀s∈ball (0:ℂ) (1/2),
      (∀l:ℕ,1≤l → l≤Ncrit → criticalOrbit d (c (φ count s)) l∉P (φ count s) '' Dk k ((Bδ*aL)^CE))∧
      Captures (criticalIter d (c (φ count s)))^[n] n (α (φ count s)) (fun σ t=>Y σ t (φ count s))
        (P (φ count s) '' Dk k ((Bδ*aL)^CE)) J₀ (gOf k (P (φ count s)) (I (φ count s)) (Bδ^CE)):=by
  let a₁:=Bδ^CE
  let a₁':=(Bδ*a₁)^CE
  let aL':=(Bδ*aL)^CE
  let aL'':=(Bδ*aL')^CE
  let q:=1-c₈*δ^2/(2*(k:ℝ))
  let ms:=⌈4*a₁'/(c₈*δ^2)⌉₊
  let ml:=⌈4*aL''/(c₈*δ^2)⌉₊
  have h1:1≤a₁:=one_le_pow₀ hB
  have hLE:∀x:ℝ,1≤x →  x≤(Bδ*x)^CE:=by
    intro x hx
    have h1':1≤Bδ*x:=by nlinarith
    exact (le_mul_of_one_le_left (by linarith) hB).trans (by simpa only [pow_one] using (pow_le_pow_right₀ h1' hCE))
  have h2:a₁≤a₁':=hLE _ h1
  have h3:1≤a₁':=h1.trans h2
  have h4:1≤aL:=h1.trans haL
  have h5:aL≤aL':=hLE _ h4
  have h6:1≤aL':=h4.trans h5
  have h7:aL'≤aL'':=hLE _ h6
  have h8:a₁'≤aL':=pow_le_pow_left₀ (by positivity) (by gcongr) CE
  have hkBig':2*a₁'<k:=hkBig
  have hkLarge':2*aL''<k:=hkLarge
  have hq0:0≤q:=by unfold q;linarith
  have hq1:q<1:=by
    have h:0<c₈*δ^2/(2*(k:ℝ)):=by positivity
    unfold q;linarith
  have hJ':J₀=j₀+count*ms+ml:=hJ
  have h0:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have hInd:∀i≤count,
      Captures (criticalIter d (c (φ i 0)))^[n] n (α (φ i 0)) (fun σ t=>Y σ t (φ i 0))
        (P (φ i 0) '' Dk k a₁') (j₀+i*ms) (gOf k (P (φ i 0)) (I (φ i 0)) a₁):=by
    intro i
    induction i with
    |zero=>intro _;simpa [hZero,a₁',a₁] using hSeed
    |succ i ih=>
      intro hi
      have hj:j₀+i*ms≤N:=by have h:=Nat.mul_le_mul_right ms (show i≤count by omega);omega
      have hj':j₀+i*ms+ms≤N:=by have h:=Nat.mul_le_mul_right ms hi;rw [Nat.succ_mul] at h;omega
      have hPrev:=ih (by omega)
      have hStep:=actual_based_capture_step hd hk hj (a₀:=a₁) (a:=a₁) (a':=a₁') (q:=q)
        (by linarith) le_rfl h2 (by linarith) hq0 hq1 (hc i) (hα i) (hαF i)
        (hD i) (hY i) (hR i) (M i) (hMα i) (hMY i) (fun s hs=>(hImage i s hs a₁ h1).1) hPrev
        (sEnd i) (hTime i)
      have hPow:q^ms*(1-a₁/(k:ℝ))≤1-a₁'/k:=actual_capture_factor hc₈ hδ hy (Nat.cast_pos.2 hk) (by linarith) h2 (by linarith) (Nat.le_ceil _)
      have hNext:Captures (criticalIter d (c (φ i (sEnd i))))^[n] n (α (φ i (sEnd i))) (fun σ t=>Y σ t (φ i (sEnd i)))
          (P (φ i (sEnd i)) '' Dk k a₁') (j₀+i*ms+ms) (gOf k (P (φ i (sEnd i))) (I (φ i (sEnd i))) a₁):=
        (hD i (sEnd i) (hTime i)).capture_shrink hd hk hq0 hq1 le_rfl h2 (by linarith) (hR i _ (hTime i)) hj' hPow hStep
      rw [hLink i (by omega)] at hNext
      simpa only [Nat.succ_mul,Nat.add_assoc] using hNext
  have hLast:=hInd count le_rfl
  have hPow:q^ml*(1-a₁'/(k:ℝ))≤1-aL''/k:=actual_capture_factor hc₈ hδ hy (Nat.cast_pos.2 hk) (by linarith) (h8.trans h7) (by linarith) (Nat.le_ceil _)
  have hBuf:Captures (criticalIter d (c (φ count 0)))^[n] n (α (φ count 0)) (fun σ t=>Y σ t (φ count 0))
      (P (φ count 0) '' Dk k aL'') J₀ (gOf k (P (φ count 0)) (I (φ count 0)) a₁):=by
    rw [hJ']
    exact (hD count 0 h0).capture_shrink hd hk hq0 hq1 h2 (h8.trans h7) (by linarith) (hR count 0 h0)
      (by omega) hPow hLast
  intro s hs
  have hFinal:=actual_based_capture_step hd hk hJN (a₀:=a₁) (a:=aL') (a':=aL'') (q:=q)
    (by linarith) (haL.trans h5) h7 (by linarith) hq0 hq1 (hc count) (hα count) (hαF count)
    (hD count) (hY count) (hR count) (M count) (hMα count) (hMY count)
    (fun s hs=>(hImage count s hs aL' h6).1) hBuf s hs
  have hMk:=actual_based_step_marks (d:=d) (k:=k) (M:=Ncrit) (c:=c∘φ count) (P:=P∘φ count) (M count)
    (hMarks s hs) (hImage count s hs aL h4).2 hAvoid
  exact ⟨hMk,hFinal⟩

end GeneralMultibrot.UnboundedActualCaptureLargeChain
