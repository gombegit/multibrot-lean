/-
Source reconstruction: genuine finite deletion of pieces already
lying wholly inside the actual younger hole union. This does not
assert their triviality; the prior collapsing homotopy must establish
the J-valued condition. All regroupings preserve one physical ordered
trace by positive reparametrization.
-/
module
public import GeneralMultibrot.ActualPrimitiveConcPruneReparam
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcRegroup
open GeneralMultibrot.ActualPrimitiveConcPruneReparam
namespace GeneralMultibrot.ActualPrimitiveConcPruneInside
set_option maxHeartbeats 3500000
variable {X:Type*}[TopologicalSpace X]{J:Set X}
open scoped Classical
def Jvalued (a:C(I,X)):Prop:=∀t:I,a t∈J
noncomputable def keep (a:C(I,X)):Bool:=decide (¬Jvalued (J:=J) a)

/-- Finite deletion after actual collapse. A head or tail is never
deleted, so no artificial constant pause at an older missing end
occurs. -/
theorem actual_prune_Jvalued :
    ∀n:ℕ,∀L:List C(I,X),∀c:C(I,X),L.length=n→Conc J L c→
      (∀a,L.head?=some a→¬Jvalued (J:=J) a)→
      (∀a,L.getLast?=some a→¬Jvalued (J:=J) a)→
      ∃w:C(I,X),Conc J (L.filter (keep (J:=J))) w∧PosReparam c w:=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro L c hLen hC hFirst hLast
    cases hC with
    | single a=>
      have ha:¬Jvalued (J:=J) c:=hFirst c rfl
      exact ⟨c,by simpa [keep,ha] using (Conc.single (J:=J) c),PosReparam.refl _⟩
    | cons a e b L h1 h2 he hb=>
      have ha:¬Jvalued (J:=J) a:=hFirst a rfl
      have hLLast:∀z,L.getLast?=some z→¬Jvalued (J:=J) z:=by
        intro z hz
        apply hLast z
        rwa [List.getLast?_cons_of_ne_nil hb.ne_nil]
      cases hb with
      | single x=>
        have hx:¬Jvalued (J:=J) b:=hLLast _ rfl
        exact ⟨glue a e b h1 h2,by simpa [keep,ha,hx] using
          (Conc.cons a e b [b] h1 h2 he (Conc.single (J:=J) b)),PosReparam.refl _⟩
      | cons x f b L h3 h4 hf hb=>
        have hx2:e 1=x 0:=by simpa [glue_zero] using h2
        by_cases hx:Jvalued (J:=J) x
        · let e':=glue e x f hx2 h3
          have hE:∀t,e' t∈J:=by
            intro t
            rcases glue_cases hx2 h3 t with ⟨u,hu,_⟩|⟨u,hu⟩|⟨u,hu,_⟩
            · rw [show e' t=e u from hu];exact he _
            · rw [show e' t=x u from hu];exact hx _
            · rw [show e' t=f u from hu];exact hf _
          let c':=midNested a e x f b h1 hx2 h3 h4
          have hC':Conc J (a::L) c':=Conc.cons a e' b L
            (by dsimp [e'];rw [glue_zero];exact h1)
            (by dsimp [e'];rw [glue_one];exact h4) hE hb
          have hR:PosReparam (glue a e (glue x f b h3 h4) h1 h2) c':=
            actual_right_middle_trace a e x f b h1 hx2 h3 h4
          have hSmall:(a::L).length<n:=by simp at hLen ⊢;omega
          obtain ⟨w,hw,hRep⟩:=ih _ hSmall (a::L) c' rfl hC'
            (by
              intro z hz
              have hEq:z=a:=by simpa using hz.symm
              rwa [hEq])
            (by
              intro z hz
              apply hLLast z
              rw [List.getLast?_cons_of_ne_nil hb.ne_nil]
              rwa [List.getLast?_cons_of_ne_nil hb.ne_nil] at hz)
          refine ⟨w,?_,hR.trans hRep⟩
          simpa [keep,ha,hx] using hw
        · have hSmall:(x::L).length<n:=by simp at hLen ⊢;omega
          obtain ⟨w,hw,hRep⟩:=ih _ hSmall (x::L) (glue x f b h3 h4) rfl
            (Conc.cons x f b L h3 h4 hf hb)
            (by
              intro z hz
              have hEq:z=x:=by simpa using hz.symm
              rwa [hEq]) hLLast
          obtain ⟨hW,hRt⟩:=actual_tail_reparam a e (glue x f b h3 h4) w h1 h2 hRep
          refine ⟨glue a e w h1 hW,?_,hRt⟩
          simpa [keep,ha,hx] using (Conc.cons a e w _ h1 hW he hw)
end GeneralMultibrot.ActualPrimitiveConcPruneInside
