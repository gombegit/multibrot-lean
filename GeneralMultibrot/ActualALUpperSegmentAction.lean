/- Recovery reconstruction: actual homeomorphic deck action and
reverse operation on the proper segment quotient. -/
module
public import GeneralMultibrot.ActualALUpperProperSegments
public import GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
open GeneralMultibrot.ActualPrimitiveProjectedNontrivial
open GeneralMultibrot.ActualALUpperProperSegments
namespace GeneralMultibrot.ActualALUpperSegmentAction
set_option maxHeartbeats 2400000
variable {X ι:Type}[TopologicalSpace X]
variable (E:MarkedEnds X ι)

theorem proper_homotopy_reverse {a b:J→X}(h:PHom a b):PHom (a∘revH) (b∘revH):=by
  obtain ⟨F,hF,h0,h1⟩:=h
  let T:unitInterval×J≃ₜunitInterval×J:=(Homeomorph.refl _).prodCongr revH
  exact ⟨F∘T,hF.comp T.isProperMap,fun t=>h0 (rev t),fun t=>h1 (rev t)⟩

theorem ptriv_of_reverse_ptriv {a:J→X}(h:PTriv (a∘revH)):PTriv a:=by
  intro K hK
  obtain ⟨b,hB,hAvoid⟩:=h K hK
  have he:((a∘revH)∘revH)=a:=funext fun t=>congrArg a (rev_rev t)
  exact ⟨b∘revH,he ▸ proper_homotopy_reverse hB,fun t=>hAvoid (rev t)⟩

def reverseRep (s:Rep E):Rep E:=by
  cases he:s.tgt with
  | none=>exact s
  | some i=>
    refine ⟨s.path∘revH,s.proper.comp revH.isProperMap,
      fun h=>s.nontriv (ptriv_of_reverse_ptriv h),i,some s.src,?_,?_⟩
    · obtain ⟨r,hr,hR⟩:=s.finish
      rw[he] at hR
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩
    · obtain ⟨r,hr,hR⟩:=s.start
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-(t:ℝ)<r;linarith)⟩

theorem reverse_rep_path(s:Rep E):(reverseRep E s).path=
    if s.tgt.isSome then s.path∘revH else s.path:=by
  obtain ⟨f,hf,hn,i,j,hstart,hfinish⟩:=s
  cases j <;> rfl

def deckRep(T:X≃ₜX)(f:ι→ι)
    (hT:∀i x,x∈E.near i→T x∈E.near (i.map f))(s:Rep E):Rep E:=by
  refine ⟨T∘s.path,T.isProperMap.comp s.proper,
    fun h=>s.nontriv ((ptriv_homeomorph_iff T s.path).1 h),f s.src,s.tgt.map f,?_,?_⟩
  · obtain ⟨r,hr,hR⟩:=s.start
    exact ⟨r,hr,fun t ht=>hT _ _ (hR t ht)⟩
  · obtain ⟨r,hr,hR⟩:=s.finish
    exact ⟨r,hr,fun t ht=>hT _ _ (hR t ht)⟩

variable [T2Space X][FirstCountableTopology X]
def reverseClass:USeg E→USeg E:=
  Quotient.lift (fun s=>mk E (reverseRep E s)) (fun s t he=>Quotient.sound (by
    change PHom (reverseRep E s).path (reverseRep E t).path
    rw[reverse_rep_path,reverse_rep_path,(actual_upper_end_labels E he).2]
    split_ifs
    · exact proper_homotopy_reverse he
    · exact he))

def deckClass(T:X≃ₜX)(f:ι→ι)
    (hT:∀i x,x∈E.near i→T x∈E.near (i.map f)):USeg E→USeg E:=
  Quotient.lift (fun s=>mk E (deckRep E T f hT s))
    (fun s t h=>Quotient.sound (proper_map_phom T.isProperMap h))

theorem deck_class_of_identity(T:X≃ₜX)(f:ι→ι)
    (hT:∀i x,x∈E.near i→T x∈E.near (i.map f))(he:∀x,T x=x)(s:USeg E):
    deckClass E T f hT s=s:=by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom (T∘a.path) a.path
  rw[show T∘a.path=a.path from funext fun t=>he _]
  exact phom_refl a.proper

theorem deck_class_comp(T V W:X≃ₜX)(f g k:ι→ι)
    (hT:∀i x,x∈E.near i→T x∈E.near (i.map f))
    (hV:∀i x,x∈E.near i→V x∈E.near (i.map g))
    (hW:∀i x,x∈E.near i→W x∈E.near (i.map k))
    (he:∀x,W x=T (V x))(s:USeg E):
    deckClass E W k hW s=deckClass E T f hT (deckClass E V g hV s):=by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom (W∘a.path) (T∘V∘a.path)
  rw[show W∘a.path=T∘V∘a.path from funext fun t=>he _]
  exact phom_refl (T.isProperMap.comp (V.isProperMap.comp a.proper))

theorem deck_reverse_commute(T:X≃ₜX)(f:ι→ι)
    (hT:∀i x,x∈E.near i→T x∈E.near (i.map f))(s:USeg E):
    deckClass E T f hT (reverseClass E s)=reverseClass E (deckClass E T f hT s):=by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom (deckRep E T f hT (reverseRep E a)).path (reverseRep E (deckRep E T f hT a)).path
  have he:(deckRep E T f hT a).tgt=a.tgt.map f:=rfl
  have hP:(deckRep E T f hT (reverseRep E a)).path=(reverseRep E (deckRep E T f hT a)).path:=by
    change T∘(reverseRep E a).path=_
    rw[reverse_rep_path,reverse_rep_path,he]
    cases a.tgt <;> rfl
  rw[hP]
  exact phom_refl (reverseRep E (deckRep E T f hT a)).proper

end GeneralMultibrot.ActualALUpperSegmentAction
