/- Finite simultaneous radial expansion supported inside ACTUAL
pairwise disjoint larger Jordan disks. The removed disks are literal
W_j in their physical charts. Exact membership and both inverse
identities hold, with no assumption that W_j is an AF equipotential. -/
module
public import GeneralMultibrot.ActualPrimitiveRadialPointExpansion
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function unitInterval
open scoped Classical
open GeneralMultibrot.ActualPrimitiveRadialPointExpansion
namespace GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
set_option maxHeartbeats 3800000
structure Frame {n:ℕ}(V:Set ℂ) where
  A:Fin n→ℂ≃ₜℂ
  R:Fin n→ℝ
  pos:∀i,1<R i
  disj:Pairwise (Disjoint on fun i=>A i ''closedBall 0 (R i))
  sub:∀i,A i ''closedBall 0 (R i)⊆V
namespace Frame
variable {n:ℕ}{V:Set ℂ}(F:Frame (n:=n) V)
def host(i:Fin n):Set ℂ:=F.A i ''ball 0 (F.R i)
def big(i:Fin n):Set ℂ:=F.A i ''closedBall 0 (F.R i)
def hole(i:Fin n):Set ℂ:=F.A i ''closedBall 0 1
def mark(i:Fin n):ℂ:=F.A i 0
def allHost:Set ℂ:=⋃i,F.host i
def punct:Set ℂ:=V\range F.mark
def thin:Set ℂ:=V\⋃i,F.hole i
theorem host_mem(i:Fin n)(z:ℂ):z∈F.host i↔‖(F.A i).symm z‖<F.R i:=by
  constructor
  · rintro ⟨w,hw,rfl⟩;rw [(F.A i).symm_apply_apply];exact mem_ball_zero_iff.1 hw
  · intro h;exact ⟨(F.A i).symm z,mem_ball_zero_iff.2 h,(F.A i).apply_symm_apply _⟩
theorem big_mem(i:Fin n)(z:ℂ):z∈F.big i↔‖(F.A i).symm z‖≤F.R i:=by
  constructor
  · rintro ⟨w,hw,rfl⟩;rw [(F.A i).symm_apply_apply];exact mem_closedBall_zero_iff.1 hw
  · intro h;exact ⟨(F.A i).symm z,mem_closedBall_zero_iff.2 h,(F.A i).apply_symm_apply _⟩
theorem hole_mem(i:Fin n)(z:ℂ):z∈F.hole i↔‖(F.A i).symm z‖≤1:=by
  constructor
  · rintro ⟨w,hw,rfl⟩;rw [(F.A i).symm_apply_apply];exact mem_closedBall_zero_iff.1 hw
  · intro h;exact ⟨(F.A i).symm z,mem_closedBall_zero_iff.2 h,(F.A i).apply_symm_apply _⟩
theorem host_sub_big(i:Fin n):F.host i⊆F.big i:=image_mono ball_subset_closedBall
theorem hole_sub_host(i:Fin n):F.hole i⊆F.host i:=image_mono (closedBall_subset_ball (F.pos i))
theorem host_sub(i:Fin n):F.host i⊆V:=(F.host_sub_big i).trans (F.sub i)
theorem closed_big(i:Fin n):IsClosed (F.big i):=((isCompact_closedBall (0:ℂ) (F.R i)).image (F.A i).continuous).isClosed
theorem open_host(i:Fin n):IsOpen (F.host i):=(F.A i).isOpenMap _ isOpen_ball
theorem host_disj:Pairwise (Disjoint on F.host):=fun i j h=>(F.disj h).mono (F.host_sub_big _) (F.host_sub_big _)
theorem mark_hole(i:Fin n):F.mark i∈F.hole i:=mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by norm_num))
theorem mark_host(i:Fin n):F.mark i∈F.host i:=F.hole_sub_host i (F.mark_hole i)
theorem thin_sub_punct:F.thin⊆F.punct:=fun z hz=>⟨hz.1,by rintro ⟨i,rfl⟩;exact hz.2 (mem_iUnion.2 ⟨i,F.mark_hole i⟩)⟩
theorem punct_ne(i:Fin n){z:ℂ}(hz:z∈F.punct):(F.A i).symm z≠0:=by
  intro he;exact hz.2 ⟨i,by change F.A i 0=z;rw [←he,(F.A i).apply_symm_apply]⟩
theorem thin_norm(i:Fin n){z:ℂ}(hz:z∈F.thin):1<‖(F.A i).symm z‖:=
  lt_of_not_ge fun h=>hz.2 (mem_iUnion.2 ⟨i,(F.hole_mem i z).2 h⟩)
def chosen(z:ℂ)(hz:z∈F.allHost):Fin n:=(mem_iUnion.1 hz).choose
theorem chosen_mem(z:ℂ)(hz:z∈F.allHost):z∈F.host (F.chosen z hz):=(mem_iUnion.1 hz).choose_spec

def locPush(i:Fin n)(s:unitInterval)(z:ℂ):ℂ:=F.A i (push (F.R i) s ((F.A i).symm z))
def locPull(i:Fin n)(z:ℂ):ℂ:=F.A i (pull (F.R i) ((F.A i).symm z))
def expand(s:unitInterval)(z:ℂ):ℂ:=if hz:z∈F.allHost then F.locPush (F.chosen z hz) s z else z
def contract(z:ℂ):ℂ:=if hz:z∈F.allHost then F.locPull (F.chosen z hz) z else z

theorem expand_on(i:Fin n)(s:unitInterval){z:ℂ}(hz:z∈F.host i):F.expand s z=F.locPush i s z:=by
  have he:z∈F.allHost:=mem_iUnion.2 ⟨i,hz⟩
  rw [expand,dif_pos he]
  have hi:F.chosen z he=i:=by by_contra hn;exact disjoint_left.1 (F.host_disj hn) (F.chosen_mem z he) hz
  rw [hi]
theorem contract_on(i:Fin n){z:ℂ}(hz:z∈F.host i):F.contract z=F.locPull i z:=by
  have he:z∈F.allHost:=mem_iUnion.2 ⟨i,hz⟩
  rw [contract,dif_pos he]
  have hi:F.chosen z he=i:=by by_contra hn;exact disjoint_left.1 (F.host_disj hn) (F.chosen_mem z he) hz
  rw [hi]
theorem expand_off(s:unitInterval){z:ℂ}(hz:z∉F.allHost):F.expand s z=z:=dif_neg hz
theorem contract_off{z:ℂ}(hz:z∉F.allHost):F.contract z=z:=dif_neg hz

theorem expand_big(i:Fin n)(s:unitInterval){z:ℂ}(hz:z∈F.big i):F.expand s z=F.locPush i s z:=by
  by_cases hi:z∈F.host i
  · exact F.expand_on i s hi
  · have hOut:z∉F.allHost:=by
      intro he;obtain ⟨j,hj⟩:=mem_iUnion.1 he
      by_cases hj':j=i
      · exact hi (hj' ▸ hj)
      · exact disjoint_left.1 (F.disj hj') (F.host_sub_big j hj) hz
    have hR:F.R i≤‖(F.A i).symm z‖:=le_of_not_gt ((F.host_mem i z).not.1 hi)
    rw [F.expand_off s hOut,locPush,push_fixed (F.R i) (F.pos i) hR,(F.A i).apply_symm_apply]
theorem contract_big(i:Fin n){z:ℂ}(hz:z∈F.big i):F.contract z=F.locPull i z:=by
  by_cases hi:z∈F.host i
  · exact F.contract_on i hi
  · have hOut:z∉F.allHost:=by
      intro he;obtain ⟨j,hj⟩:=mem_iUnion.1 he
      by_cases hj':j=i
      · exact hi (hj' ▸ hj)
      · exact disjoint_left.1 (F.disj hj') (F.host_sub_big j hj) hz
    have hR:F.R i≤‖(F.A i).symm z‖:=le_of_not_gt ((F.host_mem i z).not.1 hi)
    rw [F.contract_off hOut,locPull,pull_fixed (F.R i) (F.pos i) hR,(F.A i).apply_symm_apply]

theorem expand_in_host(i:Fin n)(s:unitInterval){z:ℂ}(hz:z∈F.punct)(hi:z∈F.host i):F.expand s z∈F.host i:=by
  rw [F.expand_on i s hi,F.host_mem,locPush,(F.A i).symm_apply_apply,push_norm _ s.property.1 (F.punct_ne i hz)]
  exact (newR_inside_iff (F.R i) (F.pos i) s.property.2).2 ((F.host_mem i z).1 hi)
theorem contract_in_host(i:Fin n){z:ℂ}(hz:z∈F.thin)(hi:z∈F.host i):F.contract z∈F.host i:=by
  rw [F.contract_on i hi,F.host_mem,locPull,(F.A i).symm_apply_apply,pull_norm _ (F.pos i) (F.thin_norm i hz)]
  exact (sub_le_self _ (le_max_left _ _)).trans_lt ((F.host_mem i z).1 hi)

theorem expand_punct(s:unitInterval){z:ℂ}(hz:z∈F.punct):F.expand s z∈F.punct:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    have hIn:=F.expand_in_host i s hz hi
    refine ⟨F.host_sub i hIn,?_⟩
    rintro ⟨j,hj⟩
    by_cases hji:j=i
    · subst j
      have h:=congrArg (fun w=>‖(F.A i).symm w‖) hj
      rw [F.expand_on i s hi,locPush,mark,(F.A i).symm_apply_apply,(F.A i).symm_apply_apply,norm_zero,
        push_norm _ s.property.1 (F.punct_ne i hz)] at h
      exact (norm_pos_iff.2 (F.punct_ne i hz)).not_ge (h ▸ newR_ge (F.R i) s.property.1)
    · exact disjoint_left.1 (F.host_disj hji) (F.mark_host j) (hj.symm ▸ hIn)
  · rw [F.expand_off s he];exact hz

theorem expand_one_thin{z:ℂ}(hz:z∈F.punct):F.expand 1 z∈F.thin:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    have hIn:=F.expand_in_host i 1 hz hi
    refine ⟨F.host_sub i hIn,?_⟩
    intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h
    by_cases hji:j=i
    · subst j
      rw [F.hole_mem,F.expand_on i 1 hi,locPush,(F.A i).symm_apply_apply] at hj
      exact (push_one_gt (F.R i) (F.pos i) (F.punct_ne i hz)).not_ge hj
    · exact disjoint_left.1 (F.host_disj hji) (F.hole_sub_host j hj) hIn
  · rw [F.expand_off 1 he]
    exact ⟨hz.1,fun h=>by obtain ⟨i,hi⟩:=mem_iUnion.1 h;exact he (mem_iUnion.2 ⟨i,F.hole_sub_host i hi⟩)⟩
theorem expand_thin(s:unitInterval){z:ℂ}(hz:z∈F.thin):F.expand s z∈F.thin:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    have hIn:=F.expand_in_host i s (F.thin_sub_punct hz) hi
    refine ⟨F.host_sub i hIn,?_⟩
    intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h
    by_cases hji:j=i
    · subst j
      rw [F.hole_mem,F.expand_on i s hi,locPush,(F.A i).symm_apply_apply,push_norm _ s.property.1 (F.punct_ne i (F.thin_sub_punct hz))] at hj
      exact (F.thin_norm i hz).not_ge ((newR_ge (F.R i) s.property.1).trans hj)
    · exact disjoint_left.1 (F.host_disj hji) (F.hole_sub_host j hj) hIn
  · rwa [F.expand_off s he]
theorem contract_punct{z:ℂ}(hz:z∈F.thin):F.contract z∈F.punct:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    have hIn:=F.contract_in_host i hz hi
    refine ⟨F.host_sub i hIn,?_⟩
    rintro ⟨j,hj⟩
    by_cases hji:j=i
    · subst j
      have h:=congrArg (fun w=>‖(F.A i).symm w‖) hj
      rw [F.contract_on i hi,locPull,mark,(F.A i).symm_apply_apply,(F.A i).symm_apply_apply,norm_zero,pull_norm _ (F.pos i) (F.thin_norm i hz)] at h
      exact (oldR_pos (F.R i) (F.pos i) (F.thin_norm i hz)).ne' h.symm
    · exact disjoint_left.1 (F.host_disj hji) (F.mark_host j) (hj.symm ▸ hIn)
  · rw [F.contract_off he];exact F.thin_sub_punct hz

theorem contract_expand{z:ℂ}(hz:z∈F.punct):F.contract (F.expand 1 z)=z:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    rw [F.contract_on i (F.expand_in_host i 1 hz hi),F.expand_on i 1 hi,locPush,locPull,(F.A i).symm_apply_apply,show ((1:unitInterval):ℝ)=1 from rfl,
      pull_push (F.R i) (F.pos i) (F.punct_ne i hz),(F.A i).apply_symm_apply]
  · rw [F.expand_off 1 he,F.contract_off he]
theorem expand_contract{z:ℂ}(hz:z∈F.thin):F.expand 1 (F.contract z)=z:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    rw [F.expand_on i 1 (F.contract_in_host i hz hi),F.contract_on i hi,locPush,locPull,(F.A i).symm_apply_apply,show ((1:unitInterval):ℝ)=1 from rfl,
      push_pull (F.R i) (F.pos i) (F.thin_norm i hz),(F.A i).apply_symm_apply]
  · rw [F.contract_off he,F.expand_off 1 he]
theorem expand_zero{z:ℂ}(hz:z∈F.punct):F.expand 0 z=z:=by
  by_cases he:z∈F.allHost
  · obtain ⟨i,hi⟩:=mem_iUnion.1 he
    rw [F.expand_on i 0 hi,locPush,show ((0:unitInterval):ℝ)=0 from rfl,push_zero _ (F.punct_ne i hz),(F.A i).apply_symm_apply]
  · exact F.expand_off 0 he
end Frame
end GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
#print axioms GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame.contract_expand
#print axioms GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore.Frame.expand_contract
