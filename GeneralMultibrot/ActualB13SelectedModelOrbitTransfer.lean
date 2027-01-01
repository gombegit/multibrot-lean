/- Exact finite marked return orbit in an actual model hybrid
chart. A chosen original parameter comparison transfers the
model's finite punctures using the original selected return
indices. No normalized parameter-fiber assumption is used. -/
module
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
public import GeneralMultibrot.LittleReturnGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_model_selected_orbit_identity {d n:ℕ}{c a:ℂ}
    (K:LittleReturn d c n)(J:ℂ≃ₜℂ)(hZero:(0:ℂ)∈littleFill K)(hJ0:J 0=0)
    {V0:Set ℂ}(hKV:littleFill K⊆V0)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)):
    ∀k:ℕ,J (criticalOrbit d c (n*k))=criticalOrbit d a k:=by
  intro k
  have hIter:∀j:ℕ,J (((criticalIter d c)^[n])^[j] 0)=(criticalIter d a)^[j] 0:=by
    intro j
    induction j with
    | zero=>simpa using hJ0
    | succ j ih=>
      have hk:((criticalIter d c)^[n])^[j] 0∈littleFill K:=
        (show MapsTo ((criticalIter d c)^[n]) (littleFill K) (littleFill K) from
          fun _ hz=>littleFill_return_invariant K hz).iterate j hZero
      rw[iterate_succ_apply',iterate_succ_apply',hConj _ (hKV hk),ih]
  simpa only[criticalOrbit,Function.iterate_mul] using hIter k

theorem actual_model_return_marks_avoid {d n:ℕ}{c a:ℂ}(hn:0<n)
    (J:ℂ≃ₜℂ)(hMk:∀k:ℕ,J (criticalOrbit d c (n*k))=criticalOrbit d a k):
    (∀x,x∉positivePostcritical d c→J x∉positivePostcritical d a)∧
    (∀M:ℕ,MapsTo J (finitePostcritical d c (n*M))ᶜ (finitePostcritical d a M)ᶜ):=by
  constructor
  · intro x hx h
    obtain ⟨k,he⟩:=Set.mem_range.mp h
    have H:criticalOrbit d c (n*(k+1))=x:=J.injective ((hMk (k+1)).trans he)
    have hnk:0<n*(k+1):=Nat.mul_pos hn (Nat.succ_pos _)
    apply hx
    refine ⟨n*(k+1)-1,?_⟩
    change criticalOrbit d c ((n*(k+1)-1)+1)=x
    rw[show (n*(k+1)-1)+1=n*(k+1) by omega]
    exact H
  · intro M x hx he
    obtain ⟨k,hk,hEq⟩:=he
    exact hx ⟨n*k,⟨Nat.mul_pos hn (Nat.zero_lt_one.trans_le hk.1),
      Nat.mul_le_mul_left n hk.2⟩,J.injective ((hMk k).trans hEq)⟩

theorem actual_paired_model_selected_punctures {d n M:ℕ}{c c' a a':ℂ}
    (hn:0<n)(J J':ℂ≃ₜℂ)(Q:ℂ≃ₜℂ)
    (hMk:∀k:ℕ,J (criticalOrbit d c (n*k))=criticalOrbit d a k)
    (hMk':∀k:ℕ,J' (criticalOrbit d c' (n*k))=criticalOrbit d a' k)
    (hQ:∀k∈Icc (1:ℕ) (n*M),Q (criticalOrbit d c k)=criticalOrbit d c' k):
    MapsTo (J'∘Q∘J.symm) (finitePostcritical d a M)ᶜ (finitePostcritical d a' M)ᶜ:=by
  intro x hx he
  obtain ⟨k,hk,hE⟩:=he
  have hnk:n*k∈Icc (1:ℕ) (n*M):=⟨Nat.mul_pos hn (Nat.zero_lt_one.trans_le hk.1),
    Nat.mul_le_mul_left n hk.2⟩
  have H:J' (Q (criticalOrbit d c (n*k)))=J' (Q (J.symm x)):=by
    rw[hQ _ hnk,hMk' k]
    exact hE
  have H':criticalOrbit d c (n*k)=J.symm x:=Q.injective (J'.injective H)
  have He:criticalOrbit d a k=x:=by rw[←hMk k,H',J.apply_symm_apply]
  exact hx ⟨k,hk,He⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
