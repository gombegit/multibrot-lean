/- Recovery reconstruction: generic actual proper-segment quotient
of an open marked surface with a genuine finite end exhaustion.
The endpoint labels are invariants of proper homotopy, not stipulated
functions on unrelated symbolic segments. -/
module
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.ActualPrimitiveProjectedNontrivial
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualALUpperProperSegments
set_option maxHeartbeats 2400000
abbrev J:=Ioo (0:ℝ) 1

structure MarkedEnds (X ι:Type)[TopologicalSpace X] where
  near:Option ι→Set X
  openNear:∀i,IsOpen (near i)
  disj:Pairwise (Disjoint on near)
  core:Set X
  compact:IsCompact core
  exhaust:coreᶜ⊆⋃i,near i

variable {X ι:Type}[TopologicalSpace X]
variable (E:MarkedEnds X ι)

structure Rep where
  path:J→X
  proper:IsProperMap path
  nontriv:¬PTriv path
  src:ι
  tgt:Option ι
  start:∃r>0,∀t:J,(t:ℝ)<r→path t∈E.near (some src)
  finish:∃r>0,∀t:J,1-r<(t:ℝ)→path t∈E.near tgt

theorem choose_small {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃t:J,(t:ℝ)<a∧(t:ℝ)<b:=by
  let r:=min 1 (min a b)
  have hp:0<r:=lt_min one_pos (lt_min ha hb)
  have h1:r≤1:=min_le_left _ _
  have h2:r≤a:=(min_le_right _ _).trans (min_le_left _ _)
  have h3:r≤b:=(min_le_right _ _).trans (min_le_right _ _)
  exact ⟨⟨r/2,half_pos hp,by linarith⟩,by change r/2<a;linarith,
    by change r/2<b;linarith⟩

theorem choose_high {a b:ℝ}(ha:0<a)(hb:0<b):
    ∃t:J,1-a<(t:ℝ)∧1-b<(t:ℝ):=by
  obtain ⟨t,ht,ht'⟩:=choose_small ha hb
  exact ⟨rev t,by change 1-a<1-(t:ℝ);linarith,
    by change 1-b<1-(t:ℝ);linarith⟩

theorem actual_low_label_unique {i j:Option ι}{p:J→X}
    (hi:∃r>0,∀t:J,(t:ℝ)<r→p t∈E.near i)
    (hj:∃r>0,∀t:J,(t:ℝ)<r→p t∈E.near j):i=j:=by
  obtain ⟨r,hr,hR⟩:=hi
  obtain ⟨s,hs,hS⟩:=hj
  obtain ⟨t,ht,ht'⟩:=choose_small hr hs
  by_contra hn
  exact disjoint_left.1 (E.disj hn) (hR t ht) (hS t ht')

theorem actual_high_label_unique {i j:Option ι}{p:J→X}
    (hi:∃r>0,∀t:J,1-r<(t:ℝ)→p t∈E.near i)
    (hj:∃r>0,∀t:J,1-r<(t:ℝ)→p t∈E.near j):i=j:=by
  obtain ⟨r,hr,hR⟩:=hi
  obtain ⟨s,hs,hS⟩:=hj
  obtain ⟨t,ht,ht'⟩:=choose_high hr hs
  by_contra hn
  exact disjoint_left.1 (E.disj hn) (hR t ht) (hS t ht')

theorem actual_upper_end_labels {s t:Rep E}(hh:PHom s.path t.path):
    s.src=t.src∧s.tgt=t.tgt:=by
  obtain ⟨B,hB,hB0,hB1⟩:=hh
  obtain ⟨r,hr,hR⟩:=s.start
  obtain ⟨q,hq,hQ⟩:=s.finish
  obtain ⟨r',hr',hR'⟩:=proper_uniform_low E.near E.openNear E.disj E.compact E.exhaust hB
    (some s.src) ⟨r,hr,fun z hz=>by rw[hB0];exact hR z hz⟩
  obtain ⟨q',hq',hQ'⟩:=proper_uniform_high E.near E.openNear E.disj E.compact E.exhaust hB
    s.tgt ⟨q,hq,fun z hz=>by rw[hB0];exact hQ z hz⟩
  refine ⟨Option.some.inj (actual_low_label_unique E ?_ t.start),actual_high_label_unique E ?_ t.finish⟩
  · exact ⟨r',hr',fun z hz=>by rw[←hB1];exact hR' 1 z hz⟩
  · exact ⟨q',hq',fun z hz=>by rw[←hB1];exact hQ' 1 z hz⟩

variable [T2Space X][FirstCountableTopology X]
def segmentSetoid:Setoid (Rep E) where
  r s t:=PHom s.path t.path
  iseqv:=⟨fun s=>phom_refl s.proper,fun h=>phom_symm h,fun h k=>phom_trans h k⟩
def USeg:=Quotient (segmentSetoid E)
def mk (s:Rep E):USeg E:=Quotient.mk _ s
def uSrc:USeg E→ι:=Quotient.lift Rep.src (fun _ _ h=>(actual_upper_end_labels E h).1)
def uTgt:USeg E→Option ι:=Quotient.lift Rep.tgt (fun _ _ h=>(actual_upper_end_labels E h).2)
@[simp] theorem actual_mk_src(s:Rep E):uSrc E (mk E s)=s.src:=rfl
@[simp] theorem actual_mk_tgt(s:Rep E):uTgt E (mk E s)=s.tgt:=rfl

end GeneralMultibrot.ActualALUpperProperSegments
