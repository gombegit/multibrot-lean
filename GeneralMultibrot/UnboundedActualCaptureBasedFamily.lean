/- Genuine based covers at every physical parameter of the capture
family, retaining the prescribed physical Frame cover at its center.
No continuity of a freely chosen based normalization is assumed. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedMovingDiskAt
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualBasedCaptureDomain
open GeneralMultibrot.UnboundedMovingDiskAt GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.UnboundedMovingOrbitTrack GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMovingScaleStep
namespace GeneralMultibrot.UnboundedActualCaptureBasedFamily
set_option maxHeartbeats 1600000

theorem actual_based_family_from_basic {d p k N:ℕ}{D:Set ℂ}{Ψ Z B:ℂ → ℂ}(A:Basic d p k N D Ψ Z B)
    (Pbase:ℤ → ℂ → ℂ)(hPper:∀i,Pbase (i+p)=Pbase i)
    (hPbase:∀i,Based (cycleSet d (p*k) (Ψ 0) (Z 0))ᶜ (contactLabels d p (Ψ 0) (B 0) i) (Pbase i)):
    ∃ P:ℂ → ℤ → ℂ → ℂ,P 0=Pbase∧
      ∀μ∈D,(∀i,P μ (i+p)=P μ i)∧
        ∀i,Based (cycleSet d (p*k) (Ψ μ) (Z μ))ᶜ (contactLabels d p (Ψ μ) (B μ) i) (P μ i):=by
  classical
  have hExists:∀μ:ℂ,∃Q:ℤ → ℂ → ℂ,μ∈D → 
      (∀i,Q (i+p)=Q i)∧∀i,Based (cycleSet d (p*k) (Ψ μ) (Z μ))ᶜ (contactLabels d p (Ψ μ) (B μ) i) (Q i):=by
    intro μ
    by_cases hm:μ∈D
    · let c':ℂ → ℂ:=fun _=>Ψ μ
      let z':ℂ → ℂ:=fun _=>Z μ
      let b':ℂ → ℂ:=fun _=>B μ
      obtain ⟨W,hW,hCard⟩:=cycMark_finset (c:=c') (z:=z') (t:=0) (A.ZP μ hm).1
      have hWSet:(W:Set ℂ)=cycleSet d (p*k) (Ψ μ) (Z μ):=hW
      have hCard2:2≤W.card:=by rw [hCard];nlinarith [A.hp,A.hk]
      have hAvoid:∀i,contactLabels d p (Ψ μ) (B μ) i∉(W:Set ℂ):=by
        intro i hi
        rw [hWSet] at hi
        obtain ⟨j,hj⟩:=hi
        have hz:=cycMark_exact (A.ZP μ hm).1 j
        have hB:=cycMark_exact (A.BP μ hm) i
        have he:orbitPoint d (Ψ μ) (Z μ) (idx (p*k) j)=orbitPoint d (Ψ μ) (B μ) (idx p i):=hj
        have hz':ExactPeriodicPoint d (Ψ μ) (orbitPoint d (Ψ μ) (B μ) (idx p i)) (p*k):=he ▸ hz
        have hEq:p*k=p:=hz'.2.symm.trans hB.2
        nlinarith [A.hp,A.hk]
      have hPer:∀i,contactLabels d p (Ψ μ) (B μ) (i+p)=contactLabels d p (Ψ μ) (B μ) i:=by
        intro i;unfold contactLabels;rw [idx_period A.hp]
      obtain ⟨Q,hQ,hBQ⟩:=actual_based_finite_family W hCard2 hAvoid hPer
      refine ⟨Q,fun _=>⟨hQ,?_⟩⟩
      rw [hWSet] at hBQ
      exact hBQ
    · exact ⟨0,fun h=>False.elim (hm h)⟩
  choose Q hQ using hExists
  let P:ℂ → ℤ → ℂ → ℂ:=fun μ=>if μ=0 then Pbase else Q μ
  refine ⟨P,by simp [P],?_⟩
  intro μ hμ
  by_cases hm:μ=0
  · subst μ;simpa [P] using And.intro hPper hPbase
  · simpa [P,hm] using hQ μ hμ

/-- Actual disk family over every point of the established scale region.
The center cover is retained, while the physical inverse return is
chosen by the proven uniform contraction (and is unique on its domain). -/
theorem actual_disk_family_from_scale {Cξ c₈:ℝ}(hCξ:1≤Cξ)(hc₈:0<c₈)(m:ℕ):
    ∃CE:ℕ,1≤CE∧∀CE':ℕ,CE≤CE' → 
    ∀{d p k N:ℕ}{D T:Set ℂ}{Ψ Z B:ℂ → ℂ}(A:Basic d p k N D Ψ Z B)(hTD:T⊆D)
    {Bδ δ L:ℝ},2≤Bδ → 0<δ → 1/δ≤Bδ → 1≤L → Real.log (10*k)≤L → Bδ^CE'≤(k:ℝ) → 
    ∀ζ:ℂ,IsPrimitiveRoot ζ k → 
      (∀μ∈T,‖(cycleMultiplier d (Ψ μ) (B μ) p)⁻¹-ζ‖≤Cξ/k^2) → 
      (∀μ∈T,c₈*δ^2/k≤1-(‖cycleMultiplier d (Ψ μ) (B μ) p‖^k)⁻¹) → 
      (∀μ∈T,∃A₀:ℝ,1≤A₀∧A₀*L≤Bδ^m∧ScaleAt d k p (Ψ μ) (cycleSet d (p*k) (Ψ μ) (Z μ)) (contactLabels d p (Ψ μ) (B μ)) A₀) → 
      ∀Pbase:ℤ → ℂ → ℂ,(∀i,Pbase (i+p)=Pbase i) → 
      (∀i,Based (cycleSet d (p*k) (Ψ 0) (Z 0))ᶜ (contactLabels d p (Ψ 0) (B 0) i) (Pbase i)) → 
      ∃ P:ℂ → ℤ → ℂ → ℂ,∃ I:ℂ → ℤ → ℂ → ℂ,P 0=Pbase∧
        (∀μ∈D,(∀i,P μ (i+p)=P μ i)∧
          ∀i,Based (cycleSet d (p*k) (Ψ μ) (Z μ))ᶜ (contactLabels d p (Ψ μ) (B μ) i) (P μ i))∧
        ∀μ∈T,∀i,DiskAt d (p*k) k (Ψ μ) (contactLabels d p (Ψ μ) (B μ) i) (P μ i) (I μ i) (Bδ^CE') (1-c₈*δ^2/(2*k)):=by
  obtain ⟨CE,hCE,hDisk⟩:=actual_uniform_diskAt hCξ hc₈ m
  refine ⟨CE,hCE,?_⟩
  intro CE' hCE' d p k N D T Ψ Z B A hTD Bδ δ L hBδ hδ hδB hL hlog hk ζ hζ hOld hDef hScale Pbase hPer hBase
  obtain ⟨P,hP0,hP⟩:=actual_based_family_from_basic A Pbase hPer hBase
  classical
  have hI:∀μ:ℂ,∀i:ℤ,∃I:ℂ → ℂ,μ∈T → DiskAt d (p*k) k (Ψ μ) (contactLabels d p (Ψ μ) (B μ) i) (P μ i) I (Bδ^CE') (1-c₈*δ^2/(2*k)):=by
    intro μ i
    by_cases hμ:μ∈T
    · obtain ⟨A₀,hA₀,hBudget,hSc⟩:=hScale μ hμ
      obtain ⟨I,hI⟩:=hDisk CE' hCE' A.hd A.hp A.hk (A.ZP μ (hTD hμ)).1 (A.BP μ (hTD hμ))
        hBδ hδ hδB hA₀ hL hlog hBudget hk le_rfl ζ hζ (hOld μ hμ) hSc (hDef μ hμ)
        (P μ) (hP μ (hTD hμ)).1 (hP μ (hTD hμ)).2 i
      exact ⟨I,fun _=>hI⟩
    · exact ⟨0,fun h=>False.elim (hμ h)⟩
  choose I hI' using hI
  exact ⟨P,I,hP0,hP,fun μ hμ i=>hI' μ i hμ⟩

end GeneralMultibrot.UnboundedActualCaptureBasedFamily
