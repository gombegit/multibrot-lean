/- The exact finite contour permutation, with the true QC and
analytic-collar type preserved by its actual nonzero complex scaling.
Directly feeds the genuine nested contour/log normalizers. -/
module
public import GeneralMultibrot.ActualAKLSContactFiniteContourChain
public import GeneralMultibrot.ActualAKLSNestedContourNormalization

@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSContactFiniteContourChain
open GeneralMultibrot.ActualAKLSNestedContourNormalization
namespace GeneralMultibrot.ActualAKLSContactQCContourChain
set_option maxHeartbeats 3000000

lemma actual_scaled_contour_QC {a:ℂ}(ha0:a≠0)(n:ℤ){F:ℂ≃ₜℂ}
    {bF:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic (F:ℂ→ℂ) bF):
    ∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (scaledHomeo a ha0 n F:ℂ→ℂ) b:=by
  obtain ⟨bA,hA⟩:=qc_affine (a:=a^n) (zpow_ne_zero _ ha0) 0
  have hA':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>a^n*z) bA:=by simpa using hA
  obtain ⟨b,h⟩:=qc_comp hA' hF
  exact ⟨b,h⟩

lemma actual_scaled_contour_holomorphic {a:ℂ}(ha0:a≠0)(n:ℤ){F:ℂ≃ₜℂ}{S:Set ℂ}
    (hF:DifferentiableOn ℂ (F:ℂ→ℂ) S):
    DifferentiableOn ℂ (scaledHomeo a ha0 n F:ℂ→ℂ) S:=hF.const_mul _

theorem actual_finite_fundamental_QC_contour_chain
    {a:ℂ}(ha0:a≠0)(ha:‖a‖<1)
    {F:ℂ≃ₜℂ}{bF:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic (F:ℂ→ℂ) bF)(hF0:0∈disk F)
    (hNest:scale a 1 (closedDisk F)⊆disk F)
    {m:ℕ}(G:Fin m→ℂ≃ₜℂ)(β:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hG:∀i,NoWanderingDomains.IsQCAnalytic (G i:ℂ→ℂ) (β i))(hG0:∀i,0∈disk (G i))
    (hFDis:∀i n,Disjoint (contour F) (scale a n (contour (G i))))
    (hPair:∀i j,i≠j→∀k l:ℤ,Disjoint (scale a k (contour (G i))) (scale a l (contour (G j))))
    {S:Set ℂ}(hFh:DifferentiableOn ℂ (F:ℂ→ℂ) S)(hGh:∀i,DifferentiableOn ℂ (G i:ℂ→ℂ) S):
    ∃k:Fin m→ℤ,∃e:Fin m≃Fin m,∃Q:ℕ→ℂ≃ₜℂ,∃b:ℕ→NoWanderingDomains.BeltramiCoeff,
      (∀i,scale a 1 (closedDisk F)⊆scale a (k i) (disk (G i))∧
        scale a (k i) (closedDisk (G i))⊆disk F)∧
      Q 0=F∧Q (m+1)=scaledHomeo a ha0 1 F∧
      (∀i:Fin m,Q (i.val+1)=scaledHomeo a ha0 (k (e i)) (G (e i)))∧
      (∀i≤m+1,0∈disk (Q i))∧
      (∀i j,i<j→j≤m+1→closedDisk (Q j)⊆disk (Q i))∧
      (∀i≤m+1,NoWanderingDomains.IsQCAnalytic (Q i:ℂ→ℂ) (b i))∧
      ∀i≤m+1,DifferentiableOn ℂ (Q i:ℂ→ℂ) S:=by
  classical
  obtain ⟨k,e,Q,hk,_,h0,hLast,hQ,hQ0,hNesting⟩:=
    actual_finite_fundamental_contour_chain ha0 ha hF0 hNest G hG0 hFDis hPair
  have hQC(i:ℕ)(hi:i≤m+1):∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (Q i:ℂ→ℂ) b:=by
    by_cases h:i=0
    · rw [h,h0];exact ⟨bF,hF⟩
    by_cases hl:i=m+1
    · rw [hl,hLast];exact actual_scaled_contour_QC ha0 1 hF
    have him:i-1<m:=by omega
    have he:(i-1)+1=i:=by omega
    rw [←he,hQ ⟨i-1,him⟩]
    exact actual_scaled_contour_QC ha0 _ (hG _)
  have hAnalytic(i:ℕ)(hi:i≤m+1):DifferentiableOn ℂ (Q i:ℂ→ℂ) S:=by
    by_cases h:i=0
    · rw [h,h0];exact hFh
    by_cases hl:i=m+1
    · rw [hl,hLast];exact actual_scaled_contour_holomorphic ha0 1 hFh
    have him:i-1<m:=by omega
    have he:(i-1)+1=i:=by omega
    rw [←he,hQ ⟨i-1,him⟩]
    exact actual_scaled_contour_holomorphic ha0 _ (hGh _)
  let b:ℕ→NoWanderingDomains.BeltramiCoeff:=fun i=>if hi:i≤m+1 then Classical.choose (hQC i hi) else bF
  have hb(i:ℕ)(hi:i≤m+1):NoWanderingDomains.IsQCAnalytic (Q i:ℂ→ℂ) (b i):=by
    rw [show b i=Classical.choose (hQC i hi) from dif_pos hi]
    exact Classical.choose_spec (hQC i hi)
  exact ⟨k,e,Q,b,hk,h0,hLast,hQ,hQ0,hNesting,hb,hAnalytic⟩

end GeneralMultibrot.ActualAKLSContactQCContourChain
