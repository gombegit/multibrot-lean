/- Rebase the literal projected proper reference to the EXACT
original oriented canonical arc of the same side class. The
single source-deck translate is the one in the two-deck
equivalence, not an unrelated choice. Source reconstruction,
fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualALTopologicalReference
public import GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1400000

theorem actual_AL_exact_oriented_reference_rebase {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){a b:Arc P h}
    (he:a.e=b.e)(hf:a.f=b.f)(n m:ℤ)
    (hArc:∀z∈S (h a.e),b.T (z+n)=a.T z+m)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃γ:ProperIdealPath (h b.e) 0 (h b.e) univ b.J,
      (∀t,γ.path t=β.path t+n)∧
      ∀t∈Ioo (0:I) 1,P b.e (γ.path t)=P a.e (β.path t):=by
  let γ:C(I,ℂ):=⟨fun t=>β.path t+(n:ℂ),β.path.continuous.add continuous_const⟩
  have hJ(x:ℝ):x+n∈b.J↔x∈a.J:=by
    change x+n∈Jv (h b.e) (h b.f) b.T↔x∈Jv (h a.e) (h a.f) a.T
    rw [←he,←hf,←Jv_shift,Jv_congr hArc]
  have hInt(t:I)(ht:t∈Ioo (0:I) 1):γ t∈S (h b.e):=by
    rw [←he];exact CanonicalIdeal.add_mem (β.interior t ht) n
  have h0:(γ 0).im=0:=by simpa [γ] using β.start.2
  have h1:(γ 1).im=h b.e:=by rw [←he];simpa [γ] using β.finish.2
  have h1J:(γ 1).re∈b.J:=by
    change (β.path 1+(n:ℂ)).re∈b.J
    rw [add_re,intCast_re]
    exact (hJ _).mpr β.finish.1
  let δ:ProperIdealPath (h b.e) 0 (h b.e) univ b.J:=⟨γ,hInt,⟨mem_univ _,h0⟩,⟨h1J,h1⟩⟩
  refine ⟨δ,fun t=>rfl,?_⟩
  intro t ht
  change P b.e (β.path t + n) = P a.e (β.path t)
  rw [←he]
  exact (H.af a.e).per (β.interior t ht) n

theorem actual_AL_same_side_reference_rebase {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){b:ℕ}(A B:SideDatum P h b)
    (hEq:Quotient.mk (actualSideSetoid P h b) A=Quotient.mk (actualSideSetoid P h b) B)
    (β:ProperIdealPath (h A.arc.e) 0 (h A.arc.e) univ A.arc.J):
    ∃γ:ProperIdealPath (h B.arc.e) 0 (h B.arc.e) univ B.arc.J,∃n:ℤ,
      A.lx+n=B.lx∧(∀t,γ.path t=β.path t+n)∧
      ∀t∈Ioo (0:I) 1,P B.arc.e (γ.path t)=P A.arc.e (β.path t):=by
  have h:=Quotient.exact hEq
  rcases h with ⟨he,hf,hl,hr,n,m,hN,hM,hArc⟩
  obtain ⟨γ,hγ,hProj⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc β
  exact ⟨γ,n,hN,hγ,hProj⟩

end GeneralMultibrot.ActualALMeasuredSelection
