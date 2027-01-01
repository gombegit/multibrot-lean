/-
Reconstructed actual trivial-piece pruning, source-only until the
central Conc cone is checked. Each deletion is supported by its own
literal Trivial witness, tracked into the new holes; no width or
nontriviality conclusion is assumed.
-/
module
public import GeneralMultibrot.ActualPrimitiveConcPruneInside
public import GeneralMultibrot.ActualPrimitiveTrivialInternalJoin
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open scoped Classical
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveEndpointConcFamily
open GeneralMultibrot.ActualPrimitiveTrivialInternalJoin
open GeneralMultibrot.ActualPrimitiveConcPruneReparam
open GeneralMultibrot.ActualPrimitiveConcPruneInside
namespace GeneralMultibrot.ActualPrimitiveConcPruneTrivial
set_option maxHeartbeats 5000000
variable {X:Type*}[TopologicalSpace X]{J F:Set X}

theorem actual_nonhead_start_in_join {L:List C(I,X)}{c:C(I,X)}(h:Conc J L c):
    ∀a∈L,a 0∈J∨L.head?=some a:=by
  induction h with
  | single a=>
    intro b hb
    have h':b=a:=by simpa using hb
    subst b
    exact Or.inr rfl
  | cons a e b L h1 h2 he hb ih=>
    intro x hx
    rcases List.mem_cons.1 hx with rfl|hx
    · exact Or.inr rfl
    · rcases ih x hx with h|h
      · exact Or.inl h
      · exact Or.inl ((concat_start hb x h) ▸ (h2 ▸ he 1))

theorem actual_first_nontrivial (hJ:IsClosed J)(hF:IsClosed F)(hD:Disjoint J F)
    {L:List C(I,X)}{c:C(I,X)}(h:Conc J L c)(hp:Proper F c)(hn:¬Trivial F c):
    ∀a,L.head?=some a→¬Trivial (J∪F) a:=by
  cases h with
  | single a=>
    intro x hx ht
    have he:x=c:=by simpa using hx.symm
    subst x
    exact hn (actual_trivial_in_older hJ hF hD ht hp.1 hp.2.1)
  | cons a e b L h1 h2 he hb=>
    intro x hx ht
    have hE:x=a:=by simpa using hx.symm
    subst x
    have hA:a 0∈F:=by simpa [glue_zero] using hp.1
    have hB:a 1∈J:=h1.symm ▸ he 0
    exact actual_trivial_not_mixed_rev hJ hF hD ht hA hB

theorem actual_last_start (hJ:IsClosed J)(hF:IsClosed F)
    {L:List C(I,X)}{c:C(I,X)}(h:Conc J L c):
    1<L.length→∀a,L.getLast?=some a→a 0∈J:=by
  induction h with
  | single a=>intro hn;norm_num at hn
  | cons a e b L h1 h2 he hb ih=>
    intro hn x hx
    have hX:L.getLast?=some x:=by rwa [List.getLast?_cons_of_ne_nil hb.ne_nil] at hx
    by_cases hL:1<L.length
    · exact ih hL x hX
    · have hLen:L.length=1:=by have hne:=List.length_pos_iff.2 hb.ne_nil;omega
      have hComp:L=[x]:=by
        cases L with
        | nil=>simp at hLen
        | cons z L=>
          have hn:L=[]:=List.length_eq_zero_iff.1 (by simpa using hLen)
          subst L
          have he:z=x:=by simpa using hX
          subst z;rfl
      subst L
      exact (concat_start hb x rfl) ▸ (h2 ▸ he 1)

theorem actual_last_nontrivial (hJ:IsClosed J)(hF:IsClosed F)(hD:Disjoint J F)
    {L:List C(I,X)}{c:C(I,X)}(h:Conc J L c)(hp:Proper F c)(hn:¬Trivial F c):
    ∀a,L.getLast?=some a→¬Trivial (J∪F) a:=by
  cases h with
  | single a=>
    intro x hx ht
    have he:x=c:=by simpa using hx.symm
    subst x
    exact hn (actual_trivial_in_older hJ hF hD ht hp.1 hp.2.1)
  | cons a e b L h1 h2 he hb=>
    intro x hx ht
    have hX:L.getLast?=some x:=by rwa [List.getLast?_cons_of_ne_nil hb.ne_nil] at hx
    have h0:x 0∈J:=by
      apply actual_last_start hJ hF (Conc.cons a e b L h1 h2 he hb) _ x hx
      simp
      exact List.length_pos_iff.2 hb.ne_nil
    have h1':x 1∈F:=by
      have hh:=concat_finish hb x hX
      rw [←hh]
      simpa [glue_one] using hp.2.1
    exact actual_trivial_not_mixed hJ hF hD ht h0 h1'

/-- All literal tricky endpoint tests are done before the homotopy;
first and last cannot collapse. Every finer trivial internal path
really moves to the newly filled union. -/
theorem actual_prune_trivial (hF:IsClosed F)(hJ:IsClosed J)(hD:Disjoint F J)
    {L:List C(I,X)}{c:C(I,X)}(hC:Conc J L c)(hPr:Proper F c)(hn:¬Trivial F c)
    (hP:∀a∈L,Proper (F∪J) a):
    ∃w:C(I,X),Conc J (L.filter (fun x=>decide (¬Trivial (F∪J) x))) w∧Hom F c w:=by
  classical
  have hP' (a:C(I,X))(ha:a∈L):Proper (J∪F) a:=by rw [union_comm];exact hP a ha
  have hFirst:=actual_first_nontrivial hJ hF hD.symm hC hPr hn
  have hLast:=actual_last_nontrivial hJ hF hD.symm hC hPr hn
  have hTstart(a:C(I,X))(ha:a∈L)(ht:Trivial (J∪F) a):a 0∈J:=by
    rcases actual_nonhead_start_in_join hC a ha with h|h
    · exact h
    · exact False.elim (hFirst a h ht)
  have hMove(a:C(I,X))(ha:a∈L):∃K:C(I×I,X),
      K.curry 0=a∧
      (∀s,(K.curry s) 0∈J∪F∧(K.curry s) 1∈J∪F)∧
      (∀s t,t≠0→t≠1→K (s,t)∉F)∧
      (Trivial (J∪F) a→Jvalued (J:=J) (K.curry 1))∧
      (¬Trivial (J∪F) a→K.curry 1=a):=by
    by_cases ht:Trivial (J∪F) a
    · obtain ⟨H,h0,hPr,h1,hAJ,_,_,_⟩:=actual_trivial_collapse_track hJ hF hD.symm ht
      have hJ1:= (hAJ (hTstart a ha ht)).2
      refine ⟨H,ContinuousMap.ext h0,?_,?_,fun _=>hJ1,fun h=>False.elim (h ht)⟩
      · intro s
        by_cases hs:s=1
        · subst s;exact ⟨h1 0,h1 1⟩
        · exact ⟨(hPr s hs).1,(hPr s hs).2.1⟩
      · intro s t ht0 ht1 hF'
        by_cases hs:s=1
        · subst s;exact disjoint_left.1 hD hF' (hJ1 t)
        · exact (hPr s hs).2.2 t ht0 ht1 (Or.inr hF')
    · let K:C(I×I,X):=⟨fun z=>a z.2,a.continuous.comp continuous_snd⟩
      refine ⟨K,rfl,fun _=>⟨(hP' a ha).1,(hP' a ha).2.1⟩,
        fun s t ht0 ht1 h=> (hP' a ha).2.2 t ht0 ht1 (Or.inr h),fun h=>False.elim (ht h),fun _=>rfl⟩
  let K(a:C(I,X)):C(I×I,X):=if h:a∈L then Classical.choose (hMove a h) else ⟨fun z=>a z.2,a.continuous.comp continuous_snd⟩
  have hK(a:C(I,X))(ha:a∈L):K a=Classical.choose (hMove a ha):=dif_pos ha
  have hInfo(a:C(I,X))(ha:a∈L):=Classical.choose_spec (hMove a ha)
  have hStart:(L.map K).map (fun H=>H.curry 0)=L:=by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id L]
    apply List.map_congr_left
    intro a ha
    change (K a).curry 0=a
    rw [hK a ha]
    exact (hInfo a ha).1
  have hEnds:∀H∈L.map K,∀s,(H.curry s) 0∈J∪F∧(H.curry s) 1∈J∪F:=by
    intro H hH s
    obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hH
    rw [hK a ha]
    exact (hInfo a ha).2.1 s
  have hInt:∀H∈L.map K,∀s t,t≠0→t≠1→H (s,t)∉F:=by
    intro H hH s t h0 h1
    obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hH
    rw [hK a ha]
    exact (hInfo a ha).2.2.1 s t h0 h1
  obtain ⟨M,hM0,hMC,hMP⟩:=actual_older_proper_conc_family hJ hF hD.symm (L.map K) hEnds hInt c
    (hStart.symm ▸ hC) hPr
  let v(a:C(I,X)):C(I,X):=(K a).curry 1
  have hV(a:C(I,X))(ha:a∈L):
      (Trivial (F∪J) a→Jvalued (J:=J) (v a))∧
      (¬Trivial (F∪J) a→v a=a∧¬Jvalued (J:=J) (v a)):=by
    rw [union_comm F J]
    have hv:v a=(Classical.choose (hMove a ha)).curry 1:=congrArg (fun H:C(I×I,X)=>H.curry 1) (hK a ha)
    rw [hv]
    refine ⟨(hInfo a ha).2.2.2.1,fun ht=>?_⟩
    have hh:=(hInfo a ha).2.2.2.2 ht
    refine ⟨hh,?_⟩
    rw [hh]
    intro hj
    let t:I:=⟨1/2,by norm_num,by norm_num⟩
    exact (hP' a ha).2.2 t (by intro h;have :=congrArg Subtype.val h;norm_num [t] at this)
      (by intro h;have :=congrArg Subtype.val h;norm_num [t] at this) (Or.inl (hj t))
  have hHead:∀a,(L.map v).head?=some a→¬Jvalued (J:=J) a:=by
    intro a ha
    cases L with
    | nil=>simp at ha
    | cons x L=>
      have hEq:v x=a:=by simpa using ha
      rw [←hEq]
      exact ((hV x (by simp)).2 (by rw [union_comm]; exact hFirst x rfl)).2
  have hTail:∀a,(L.map v).getLast?=some a→¬Jvalued (J:=J) a:=by
    intro a ha
    rw [List.getLast?_map] at ha
    obtain ⟨x,hx,hx'⟩:=Option.map_eq_some_iff.mp ha
    have hxL:x∈L:=List.mem_of_getLast? hx
    rw [←hx']
    exact ((hV x hxL).2 (by rw [union_comm];exact hLast x hx)).2
  have hC':Conc J (L.map v) (M.curry 1):=by simpa [v,List.map_map,Function.comp_def] using hMC 1
  obtain ⟨w,hw,hR⟩:=actual_prune_Jvalued (L.map v).length (L.map v) (M.curry 1) rfl hC' hHead hTail
  have hFilterAux (A:List C(I,X))
      (hA:∀a∈A,(Trivial (F∪J) a→Jvalued (J:=J) (v a))∧
        (¬Trivial (F∪J) a→v a=a∧¬Jvalued (J:=J) (v a))):
      (A.map v).filter (keep (J:=J))=A.filter (fun x=>decide (¬Trivial (F∪J) x)):=by
    induction A with
    | nil=>rfl
    | cons a L ih=>
      have hh:=hA a (by simp)
      by_cases ht:Trivial (F∪J) a
      · simp [keep,ht,hh.1 ht]
        exact ih (fun x hx=>hA x (by simp [hx]))
      · obtain ⟨he,hn⟩:=hh.2 ht
        have hn':¬Jvalued (J:=J) a:=he ▸ hn
        simp [keep,ht,he,hn']
        exact ih (fun x hx=>hA x (by simp [hx]))
  rw [hFilterAux L hV] at hw
  have hCM:Hom F c (M.curry 1):=hom_iff.2 ⟨M,fun t=>by change M.curry 0 t=c t;rw [hM0],fun _=>rfl,hMP⟩
  exact ⟨w,hw,hCM.trans (Positive_to_ProperHom hR (hMP 1))⟩
end GeneralMultibrot.ActualPrimitiveConcPruneTrivial
