/- The exact intrinsic class dictionary for the honest restriction
from the whole end system (including the outer end) to the
physical inner holes. Every retained horizontal class has actual
inner endpoints. Both integer turns and the actual conformal
transition are retained. No equivalence of merely projected
landing vertices is used.
Recovered source pending fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.ActualALOrientedClassAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
open GeneralMultibrot.CanonicalActualALRealizationStep (actualSideTrivialRep)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

variable {p b:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}

def pushInnerArc (a:Arc (fun i=>P (some i)) (fun i=>h (some i))):Arc P h:=
  ⟨some a.e,some a.f,a.T,a.T',a.L,a.N⟩

def pushInnerDatum (a:SideDatum (fun i=>P (some i)) (fun i=>h (some i)) b):SideDatum P h b:=
  ⟨pushInnerArc a.arc,a.left,a.right,a.lx,a.rx⟩

def pushInnerPeripheral (a:PeripheralDatum (Fin p) b):PeripheralDatum (Option (Fin p)) b:=
  ⟨some a.endId,a.left,a.right,a.turn⟩

theorem pushInnerDatum_equiv (a a':SideDatum (fun i=>P (some i)) (fun i=>h (some i)) b):
    (pushInnerDatum a).Equiv (pushInnerDatum a')↔a.Equiv a':=by
  constructor
  · rintro ⟨he,hf,hl,hr,n,m,hn,hm,hT⟩
    exact ⟨Option.some.inj he,Option.some.inj hf,hl,hr,n,m,hn,hm,hT⟩
  · rintro ⟨he,hf,hl,hr,n,m,hn,hm,hT⟩
    exact ⟨congrArg some he,congrArg some hf,hl,hr,n,m,hn,hm,hT⟩

def pushInnerClass:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b→IntrinsicClass P h b:=
  Sum.map (Quotient.map pushInnerDatum (fun a a' e=>(pushInnerDatum_equiv a a').2 e)) pushInnerPeripheral

theorem push_inner_class_injective:
    Injective (pushInnerClass (P:=P) (h:=h) (b:=b)):=by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      induction x using Quotient.inductionOn with
      | h x =>
        induction y using Quotient.inductionOn with
        | h y =>
          have he:Quotient.mk (actualSideSetoid P h b) (pushInnerDatum x)=
              Quotient.mk _ (pushInnerDatum y):=Sum.inl.inj hxy
          exact congrArg Sum.inl (Quotient.sound ((pushInnerDatum_equiv x y).1 (Quotient.exact he)))
    | inr y=>simp [pushInnerClass] at hxy
  | inr x =>
    cases y with
    | inl y=>simp [pushInnerClass] at hxy
    | inr y =>
      have he:pushInnerPeripheral x=pushInnerPeripheral y:=Sum.inr.inj hxy
      cases x
      cases y
      simp only [pushInnerPeripheral,PeripheralDatum.mk.injEq,Option.some.injEq] at he
      aesop

theorem actual_inner_datum_of_endpoints (a:SideDatum P h b)(he:a.arc.e≠none)(hf:a.arc.f≠none):
    ∃D:SideDatum (fun i=>P (some i)) (fun i=>h (some i)) b,pushInnerDatum D=a:=by
  rcases a with ⟨⟨e,f,T,T',L,N⟩,u,v,k,l⟩
  cases e with
  | none=>exact False.elim (he rfl)
  | some i=>
    cases f with
    | none=>exact False.elim (hf rfl)
    | some j=>exact ⟨⟨⟨i,j,T,T',L,N⟩,u,v,k,l⟩,rfl⟩

theorem actual_inner_class_image :
    Set.range (pushInnerClass (P:=P) (h:=h) (b:=b))={x|InnerMarkedClass x}:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    cases y with
    | inl y =>
      induction y using Quotient.inductionOn with
      | h E=>exact ⟨pushInnerDatum E,rfl,by simp [pushInnerDatum,pushInnerArc],by simp [pushInnerDatum,pushInnerArc]⟩
    | inr y=>exact Option.some_ne_none _
  · intro hx
    cases x with
    | inl X =>
      obtain ⟨E,hE,he,hf⟩:=hx
      obtain ⟨D,rfl⟩:=actual_inner_datum_of_endpoints E he hf
      exact ⟨Sum.inl (Quotient.mk _ D),congrArg Sum.inl hE⟩
    | inr E =>
      rcases E with ⟨i,u,v,n⟩
      cases i with
      | none=>exact False.elim (hx rfl)
      | some i=>exact ⟨Sum.inr ⟨i,u,v,n⟩,rfl⟩

/-- The same original proper path belongs to its inner class
exactly when it belongs to the image class on the whole surface. -/
theorem actual_inner_path_rep_iff (l u:Option (Fin p)→Fin b→ℝ)
    (x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b)(γ:C(I,ℂ)):
    actualIntrinsicPathRep (fun i=>l (some i)) (fun i=>u (some i)) x γ↔
      actualIntrinsicPathRep l u (pushInnerClass x) γ:=by
  constructor
  · intro hx
    cases x with
    | inl q=>
      obtain ⟨D,hD,α,hα,hPhys,y,hy,hFar⟩:=hx
      refine ⟨pushInnerDatum D,?_,α,hα,hPhys,y,hy,hFar⟩
      change Quotient.mk _ (pushInnerDatum D)=Quotient.map pushInnerDatum _ q
      rw [←hD];rfl
    | inr E=>exact hx
  · intro hx
    cases x with
    | inl X=>
      induction X using Quotient.inductionOn with
      | h D=>
        obtain ⟨E,hE,α,hα,hPhys,y,hy,hFar⟩:=hx
        have hEq:(pushInnerDatum D).Equiv E:=Quotient.exact hE.symm
        have he:E.arc.e≠none:=hEq.1 ▸ Option.some_ne_none _
        have hf:E.arc.f≠none:=hEq.2.1 ▸ Option.some_ne_none _
        obtain ⟨D',hD'⟩:=actual_inner_datum_of_endpoints E he hf
        subst E
        have hD'':D'.Equiv D:=(pushInnerDatum_equiv D' D).1 (Quotient.exact hE)
        exact ⟨D',Quotient.sound hD'',α,hα,hPhys,y,hy,hFar⟩
    | inr E=>exact hx

theorem actual_inner_essential_iff (num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)
    (x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b):
    EssentialMarkedPair (fun i=>num (some i)) (fun i=>r (some i)) x↔
      EssentialMarkedPair num r (pushInnerClass x):=by
  cases x <;> rfl

theorem actual_inner_proper_avoiding_push (l u:Option (Fin p)→Fin b→ℝ)
    (x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b)(D:Set ℂ)
    (hx:actualIntrinsicProperAvoiding (fun i=>l (some i)) (fun i=>u (some i)) x D):
    actualIntrinsicProperAvoiding l u (pushInnerClass x) D:=by
  cases x with
  | inl q=>
    obtain ⟨E,hE,α,hα,hPhys,y,hy,hFar⟩:=hx
    refine ⟨pushInnerDatum E,?_,α,hα,hPhys,y,hy,hFar⟩
    change Quotient.mk _ (pushInnerDatum E)=Quotient.map pushInnerDatum _ q
    rw [←hE];rfl
  | inr E=>exact hx

theorem actual_inner_trivial_hop_restrict (l u:Option (Fin p)→Fin b→ℝ)
    {γ:C(I,ℂ)}(hRep:InnerTrivialOrHopRep (P:=P) (h:=h) l u γ):
    actualTrivialOrHopRep (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) γ:=by
  obtain ⟨i,hi,rest⟩:=hRep
  cases i with
  | none=>exact False.elim (hi rfl)
  | some i=>exact ⟨i,rest⟩

/-- Reverse push of a side-trivial witness is automatic when it
came from the honest inner system. -/
theorem actual_inner_side_trivial_push (l u:Option (Fin p)→Fin b→ℝ)
    {γ:C(I,ℂ)}(hRep:actualSideTrivialRep (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) γ):
    actualSideTrivialRep (P:=P) (h:=h) l u γ:=by
  obtain ⟨i,rest⟩:=hRep
  exact ⟨some i,rest⟩

end GeneralMultibrot.ActualALMeasuredSelection
