/- Actual AL6.3 complete NO-CONTACT class avoidance. The sole
fine gap either collapses to a forbidden nonessential old
class, or its one selected actual essential inverse yields the
avoiding original proper class, preserving both real marks. -/
module
public import GeneralMultibrot.ActualALAllContactSplice
public import GeneralMultibrot.ActualALNoContactHopExclusion
public import GeneralMultibrot.ActualALWholeSelectedEssential

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALAllContactSplice GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.ActualALSelectedEssentialGap GeneralMultibrot.ActualALWholeSelectedEssential
open GeneralMultibrot.ActualALNoContactHopExclusion GeneralMultibrot.ActualALContactGapTiming
open GeneralMultibrot.ActualALReverseSelectedGap GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.CanonicalActualConsecutivePaddedMarks GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
namespace GeneralMultibrot.ActualALNoContactSplice
set_option maxHeartbeats 3400000

theorem actual_AL_no_contact_splice {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y Z Periodic Davo Bad Cusp Cusp':Set ℂ}{A M W:ι→Set ℂ}
    {ψ ξ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HS:Sys Z (fun i=>𝓝ˢ (A i)) P h)
    (RF:∀i,ReflectedOrdinaryEnd (ξ i) (P i) (h i))
    (hA:∀i,IsCompact (A i))(hDis:Pairwise (Disjoint on A))
    {bs:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))(hp:∀i,r i (num i)=r i 0+1)
    (hMarks:∀i x,x∈actualRealRayMarks hd c (M i) (RF i)↔∃j:Fin (num i),∃n:ℤ,x=r i j+n)
    (hMsub:∀i,M i⊆Cusp)(hMtar:∀i,MapsTo (criticalIter d c) (M i) Cusp')
    (hSafe:MapsTo (criticalIter d c) (Z\Davo) Bad)
    {Q Q' T U:ℂ→ℂ}{k l e f:ℝ}{i j:ι}
    (E₀:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF i Q k)
    (E₁:Host hd c Y Z Periodic Davo A M W ψ ξ P h RF j Q' l)
    (hTrace:A i∩Periodic⊆E₀.E.K)
    (hSame:e=0→actualRealRayMarks hd c E₁.E.M E₁.E.RC=actualRealRayMarks hd c E₀.E.M E₀.E.RC)
    (hKind:e=0→T=id)
    (hEssential:e=0→¬((E₀.lo=E₁.lo∧E₀.hi=E₁.hi)∨E₀.hi=E₁.lo∨E₁.hi=E₀.lo))
    (L:Lift Q Q' k l T U)
    {J K J' K':Set ℝ}(hJ:Convex ℝ J)(hK:Convex ℝ K)
    (α:ProperIdealPath k 0 e J K)(β:ProperIdealPath l 0 f J' K')
    (hβ:∀s∈Ioo (0:I) 1,T (α.path s)=β.path (unitInterval.symm s))
    (h₀:(α.path 0).re∈Ioo E₀.lo E₀.hi)(h₁:(β.path 0).re∈Ioo E₁.lo E₁.hi)
    (hNearSet:Ioo E₀.lo E₀.hi⊆J)
    (hFarSet:∀y∈Ioo E₁.lo E₁.hi,∃z:ℂ,z.re∈K∧z.im=e∧Tendsto U (𝓝[S l] (y:ℂ)) (𝓝 z))
    {p q:ℂ}(γ:Path p q)(hPhys:∀t∈Ioo (0:I) 1,Q (α.path t)=γ t)
    (hpK:p∈E₀.E.K)(hqK:q∈E₁.E.K)(hNo:∀t:I,γ t∉Cusp)
    (hChoice:ActualAvoidingChoice (P:=P) (h:=h) (b:=bs) (paddedLo num r) (paddedHi num r)
      (fun i=>actualRealRayMarks hd c (M i) (RF i)) (criticalIter d c) γ.toContinuousMap Bad Cusp'):
    ∃δ:ProperIdealPath k 0 e J K,(∀t∈Ioo (0:I) 1,Q (δ.path t)∈Davo)∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=α.path t)∧(∀t,H (1,t)=δ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S k)∧(∀s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀s,(H (s,1)).re∈K∧(H (s,1)).im=e:=by
  have hpA:p∈A i:=E₀.E.Ksub hpK
  have hqA:q∈A j:=E₁.E.Ksub hqK
  have hNear(a:ι)(ha:p∈A a):a=i:=by
    by_contra he;exact disjoint_left.mp (hDis he) ha hpA
  have hFar(a:ι)(ha:q∈A a):a=j:=by
    by_contra he;exact disjoint_left.mp (hDis he) ha hqA
  have hpNo:p∉M i:=fun hz=>hNo 0 (γ.source.symm ▸ hMsub i hz)
  have hqNo:q∉M j:=fun hz=>hNo 1 (γ.target.symm ▸ hMsub j hz)
  rcases hChoice with hHop|⟨δ,⟨D⟩,hδ₀,hδ₁,hAvoid⟩
  · obtain ⟨a,u,v,n,m,ω,hω₀,hω₁,hω,hRel⟩:=hHop
    have h0:=actual_literal_gap_start_mem (hA a) (HS.af a) ω γ.toContinuousMap hω
    have h1:=actual_literal_peripheral_gap_finish_mem (hA a) (HS.af a) ω γ.toContinuousMap hω
    have he:a=i:=hNear a (by simpa using h0)
    subst a
    have hqI:q∈A i:=by simpa using h1
    have hqOld:q∈E₀.E.K:=hTrace ⟨hqI,E₁.periodic hqK⟩
    have hF₀:=actual_padded_interval_consecutive num r hr hp hMarks hω₀
    have hF₁:=actual_padded_interval_consecutive num r hr hp hMarks hω₁
    have hF₀':paddedLo num r i u+n∈actualRealRayMarks hd c (M i) E₀.E.RF∧
        paddedHi num r i u+n∈actualRealRayMarks hd c (M i) E₀.E.RF∧Disjoint (actualRealRayMarks hd c (M i) E₀.E.RF)
          (Ioo (paddedLo num r i u+n) (paddedHi num r i u+n)):=by
      rw[E₀.eqRF];exact ⟨hF₀.1,hF₀.2.1,hF₀.2.2.symm⟩
    have hF₁':paddedLo num r i v+m∈actualRealRayMarks hd c (M i) E₀.E.RF∧
        paddedHi num r i v+m∈actualRealRayMarks hd c (M i) E₀.E.RF∧Disjoint (actualRealRayMarks hd c (M i) E₀.E.RF)
          (Ioo (paddedLo num r i v+m) (paddedHi num r i v+m)):=by
      rw[E₀.eqRF];exact ⟨hF₁.1,hF₁.2.1,hF₁.2.2.symm⟩
    exact False.elim (actual_AL_no_contact_hop_excludes_essential (Kall:=Periodic) hd hc E₀.E L α β hβ E₀.consecutive
      (fun he=>by rw[←hSame he];exact E₁.consecutive) h₀ h₁ hKind hEssential γ hqOld hPhys ω hω₀ hω₁ hF₀' hF₁' hRel hω)
  · have h0:=actual_literal_gap_start_mem (hA D.near) (HS.af D.near) D.α γ.toContinuousMap D.physicalOrig
    obtain ⟨R,hnear,_,_,_,_,_,_,_,_⟩:=actual_AL_reverse_selected_gap HS D
    have h1:=actual_literal_gap_start_mem (hA R.near) (HS.af R.near) R.α (reversePhysical γ.toContinuousMap) R.physicalOrig
    have hI:D.near=i:=hNear _ (by simpa using h0)
    have hJ₀:D.far=j:=hFar _ (by simpa[reversePhysical,hnear] using h1)
    subst i
    subst j
    exact actual_AL_whole_selected_essential_avoidance hd hc HS RF γ.toContinuousMap δ D E₀.E E₁.E E₀.eqRF E₁.eqRF L hJ hK α β hβ
      γ (fun _=>rfl) hpK hpNo hqK hqNo hPhys E₀.consecutive E₁.consecutive E₀.ordered E₀.short E₁.ordered E₁.short
      h₀ h₁ hNearSet hFarSet (hMtar _) (hMtar _) hδ₀ hδ₁ hSafe hAvoid

end GeneralMultibrot.ActualALNoContactSplice
