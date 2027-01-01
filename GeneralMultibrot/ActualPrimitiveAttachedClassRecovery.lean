/- RECONSTRUCTED unverified. Proper open attached path around actual
unsmoothed core components; no landing assumption on the original
little continuum. Literal compact raw crossing is retained unchanged. -/
module
public import GeneralMultibrot.ActualPrimitiveSemiClosedCollarData
public import GeneralMultibrot.ActualPrimitiveRadialTailRecovery
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.ContinuousMap.Basic
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
set_option Elab.async false
set_option maxHeartbeats 4200000
local notation "I₀"=>unitInterval
abbrev J:=Ioo (0:ℝ) 1

def coreUnion {ι:Type*}(G:ι→Set ℂ):Set ℂ:=⋃i,G i

theorem actual_proper_open_tail {Y:Set ℂ}(f:J→Y)(hf:Continuous f)
    (hTail:∀C:Set Y,IsCompact C→∃ε>0,∀t:J,
      ((t:ℝ)<ε∨1-ε<(t:ℝ))→f t∉C):IsProperMap f:=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hf,?_⟩
  intro C hC
  obtain ⟨e,he,hE⟩:=hTail C hC
  let ε:=min e (1/4)
  have hε:0<ε:=lt_min he (by norm_num)
  let A:Set ℝ:=Icc ε (1-ε)
  have hAJ:A⊆J:=fun z hz=>⟨hε.trans_le hz.1,hz.2.trans_lt (sub_lt_self _ hε)⟩
  let B:Set J:=Subtype.val ⁻¹' A
  have hBc:IsCompact B:=by
    rw [Subtype.isCompact_iff]
    have hEq:Subtype.val '' B=A:=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ht
      · intro hz;exact ⟨⟨z,hAJ hz⟩,hz,rfl⟩
    rw [hEq]
    exact isCompact_Icc
  apply hBc.of_isClosed_subset (hC.isClosed.preimage hf)
  intro t ht
  refine ⟨?_,?_⟩
  · by_contra! hn
    exact hE _ (Or.inl (hn.trans_le (min_le_left _ _))) ht
  · by_contra! hn
    have hh:ε≤e:=min_le_left _ _
    exact hE _ (Or.inr (by linarith)) ht

variable {ι:Type*}(W G:ι→Set ℂ)(A:∀i,Collar (W i) (G i))
variable {i j:ι}(γ:C(I₀,ℂ))
def middleTime(t:J):I₀:=projIcc 0 1 zero_le_one (3*(t:ℝ)-1)
def middleAt(u:I₀):J:=⟨(1+(u:ℝ))/3,by have:=u.2.1;linarith,by have:=u.2.2;linarith⟩
theorem middleAt_val(u:I₀):(middleTime (middleAt u))=u:=by
  apply Subtype.ext
  change ((projIcc 0 1 zero_le_one (3*((1+(u:ℝ))/3)-1)):ℝ)=(u:ℝ)
  rw [show 3*((1+(u:ℝ))/3)-1=(u:ℝ) by ring,projIcc_val _ _]

structure Attached (i j:ι)(γ:C(I₀,ℂ)) where
  path:J→↥((coreUnion G)ᶜ)
  continuous:Continuous path
  proper:IsProperMap path
  injective:Injective path
  raw_eq:∀u:I₀,(path (middleAt u):ℂ)=γ u
  start_in:∀t:J,(t:ℝ)≤1/3→(path t:ℂ)∈closure (W i)\G i
  finish_in:∀t:J,2/3≤(t:ℝ)→(path t:ℂ)∈closure (W j)\G j
  start_low:∀O:Set ℂ,IsOpen O→G i⊆O→∃ε>0,∀t:J,(t:ℝ)<ε→(path t:ℂ)∈O
  finish_low:∀O:Set ℂ,IsOpen O→G j⊆O→∃ε>0,∀t:J,1-ε<(t:ℝ)→(path t:ℂ)∈O

variable (hWo:∀i,IsOpen (W i)) (hD:Pairwise (Disjoint on fun i=>closure (W i)))
variable (hG:∀i,G i⊆W i)
variable (h0:γ 0∈frontier (W i)) (h1:γ 1∈frontier (W j))
variable (hMid:∀u:I₀,u≠0→u≠1→∀k:ι,γ u∉closure (W k))
variable (hInj:Injective γ)

include hWo hD hG h0 h1 hMid hInj in
theorem actual_radial_attached_source_block:
    ∃S:Attached W G i j γ,∃s v:ℝ,
      (A i).rad (s,1)=γ 0∧(A j).rad (v,1)=γ 1∧
      (∀t:J,(t:ℝ)≤1/3→(S.path t:ℂ)=(A i).rad (s,3*(t:ℝ)))∧
      (∀t:J,2/3≤(t:ℝ)→(S.path t:ℂ)=(A j).rad (v,3*(1-(t:ℝ))))∧
      (∀t:J,1/3≤(t:ℝ)→(t:ℝ)≤2/3→(S.path t:ℂ)=γ (middleTime t)):=by
  obtain ⟨s,hS⟩:∃s:ℝ,(A i).rad (s,1)=γ 0:=(A i).outerOnto _ h0
  obtain ⟨v,hV⟩:∃v:ℝ,(A j).rad (v,1)=γ 1:=(A j).outerOnto _ h1
  let l:J→ℂ:=fun t=>(A i).rad (s,3*(t:ℝ))
  let m:J→ℂ:=fun t=>γ (middleTime t)
  let r:J→ℂ:=fun t=>(A j).rad (v,3*(1-(t:ℝ)))
  let L:Set J:={t|(t:ℝ)≤1/3}
  let M:Set J:={t|1/3≤(t:ℝ)∧(t:ℝ)≤2/3}
  let R:Set J:={t|2/3≤(t:ℝ)}
  have hLc:IsClosed L:=isClosed_le continuous_subtype_val continuous_const
  have hMc:IsClosed M:=(isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)
  have hRc:IsClosed R:=isClosed_le continuous_const continuous_subtype_val
  let f:J→ℂ:=fun t=>if (t:ℝ)≤1/3 then l t else if (t:ℝ)≤2/3 then m t else r t
  have hfL:EqOn f l L:=by intro t ht;exact if_pos ht
  have hfM:EqOn f m M:=by
    intro t ht
    by_cases h:(t:ℝ)≤1/3
    · have hEq:(t:ℝ)=1/3:=le_antisymm h ht.1
      have hM0:middleTime t=0:=by apply Subtype.ext;simp [middleTime,hEq]
      change (if (t:ℝ)≤1/3 then l t else if (t:ℝ)≤2/3 then m t else r t)=m t
      rw [if_pos h,show l t=γ 0 by dsimp [l];rw [hEq,show (3*(1/3):ℝ)=1 by norm_num];exact hS,
        show m t=γ 0 by dsimp [m];rw [hM0]]
    · exact (if_neg h).trans (if_pos ht.2)
  have hfR:EqOn f r R:=by
    intro t ht
    by_cases h:(t:ℝ)≤2/3
    · have he:(t:ℝ)=2/3:=le_antisymm h ht
      have hm:middleTime t=1:=by apply Subtype.ext;norm_num [middleTime,he]
      have hNot:¬(t:ℝ)≤1/3:=by rw [he];norm_num
      change (if (t:ℝ)≤1/3 then l t else if (t:ℝ)≤2/3 then m t else r t)=r t
      rw [if_neg hNot,if_pos h,show m t=γ 1 by dsimp [m];rw [hm]]
      dsimp [r]
      rw [he,show (3*(1-2/3):ℝ)=1 by norm_num,hV]
    · have hNot:¬(t:ℝ)≤1/3:=by linarith
      exact (if_neg hNot).trans (if_neg h)
  have hLArg:Continuous (fun t:J=>(s,3*(t:ℝ))):=by fun_prop
  have hlc:ContinuousOn l L:=(A i).cont.comp hLArg.continuousOn (by
    intro t ht
    change (t:ℝ)≤1/3 at ht
    change (s,3*(t:ℝ))∈univ×ˢ Ioc 0 1
    exact ⟨mem_univ _,mul_pos (by norm_num) t.2.1,by change 3*(t:ℝ)≤1;linarith⟩)
  have hmc:Continuous m:=γ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have hRArg:Continuous (fun t:J=>(v,3*(1-(t:ℝ)))):=by fun_prop
  have hrc:ContinuousOn r R:=(A j).cont.comp hRArg.continuousOn (by
    intro t ht
    change 2/3≤(t:ℝ) at ht
    change (v,3*(1-(t:ℝ)))∈univ×ˢ Ioc 0 1
    exact ⟨mem_univ _,mul_pos (by norm_num) (sub_pos.2 t.2.2),by change 3*(1-(t:ℝ))≤1;linarith⟩)
  have hUnion:(L∪M)∪R=univ:=by
    ext t
    constructor
    · intro _;trivial
    · intro _
      by_cases h:(t:ℝ)≤1/3
      · exact Or.inl (Or.inl h)
      by_cases h':(t:ℝ)≤2/3
      · exact Or.inl (Or.inr ⟨(lt_of_not_ge h).le,h'⟩)
      · exact Or.inr (lt_of_not_ge h').le
  have hfc:Continuous f:=continuousOn_univ.1 (hUnion ▸
    ((hlc.congr hfL).union_of_isClosed (hmc.continuousOn.congr hfM) hLc hMc).union_of_isClosed
      (hrc.congr hfR) (hLc.union hMc) hRc)
  have hStart(t:J)(ht:t∈L):f t∈closure (W i)\G i:=by
    rw [hfL ht]
    change (t:ℝ)≤1/3 at ht
    rcases lt_or_eq_of_le ht with hlt|he
    · have hh:3*(t:ℝ)∈Ioo 0 1:=⟨mul_pos (by norm_num) t.2.1,by linarith⟩
      exact ⟨subset_closure ((A i).interior _ _ hh).1,((A i).interior _ _ hh).2⟩
    · have hEq:l t=γ 0:=by dsimp [l];rw [he,show (3*(1/3):ℝ)=1 by norm_num,hS]
      rw [hEq]
      exact ⟨h0.1,fun hn=>h0.2 ((hWo i).interior_eq.symm ▸ hG i hn)⟩
  have hFinish(t:J)(ht:t∈R):f t∈closure (W j)\G j:=by
    rw [hfR ht]
    change 2/3≤(t:ℝ) at ht
    rcases lt_or_eq_of_le ht with hlt|he
    · have hh:3*(1-(t:ℝ))∈Ioo 0 1:=⟨mul_pos (by norm_num) (sub_pos.2 t.2.2),by linarith⟩
      exact ⟨subset_closure ((A j).interior _ _ hh).1,((A j).interior _ _ hh).2⟩
    · have hEq:r t=γ 1:=by dsimp [r];rw [←he,show (3*(1-2/3):ℝ)=1 by norm_num,hV]
      rw [hEq]
      exact ⟨h1.1,fun hn=>h1.2 ((hWo j).interior_eq.symm ▸ hG j hn)⟩
  have hGavoid {k:ι}{z:ℂ}(hz:z∈closure (W k)\G k):z∈(coreUnion G)ᶜ:=by
    intro h
    obtain ⟨x,hx⟩:=mem_iUnion.1 h
    by_cases he:x=k
    · exact hz.2 (he ▸ hx)
    · exact disjoint_left.1 (hD he) (subset_closure (hG x hx)) hz.1
  have hX(t:J):f t∈(coreUnion G)ᶜ:=by
    by_cases h:t∈L
    · exact hGavoid (hStart t h)
    by_cases h':t∈R
    · exact hGavoid (hFinish t h')
    have hMidTime:1/3<(t:ℝ)∧(t:ℝ)<2/3:=⟨lt_of_not_ge h,lt_of_not_ge h'⟩
    have htM:t∈M:=⟨hMidTime.1.le,hMidTime.2.le⟩
    rw [hfM htM]
    intro hMem
    obtain ⟨k,hk⟩:=mem_iUnion.1 hMem
    have hVal:(middleTime t:ℝ)=3*(t:ℝ)-1:=by
      unfold middleTime
      rw [projIcc_of_mem]
      exact ⟨by linarith [hMidTime.1],by linarith [hMidTime.2]⟩
    have hu0:middleTime t≠0:=fun he=>by have hh:=congrArg Subtype.val he;rw [hVal] at hh;change 3*(t:ℝ)-1=0 at hh;linarith [hMidTime.1]
    have hu1:middleTime t≠1:=fun he=>by have hh:=congrArg Subtype.val he;rw [hVal] at hh;change 3*(t:ℝ)-1=1 at hh;linarith [hMidTime.2]
    exact hMid _ hu0 hu1 k (subset_closure (hG k hk))
  let β:J→↥((coreUnion G)ᶜ):=fun t=>⟨f t,hX t⟩
  have hβc:Continuous β:=hfc.subtype_mk _
  have hLow(O:Set ℂ)(ho:IsOpen O)(hGO:G i⊆O):∃ε>0,∀t:J,(t:ℝ)<ε→f t∈O:=by
    obtain ⟨δ,hδ,hNear⟩:=(A i).low O ho hGO
    let ε:=(min δ 1)/3
    refine ⟨ε,div_pos (lt_min hδ one_pos) (by norm_num),?_⟩
    intro t ht
    have hL:t∈L:=by dsimp [L];have hh:=min_le_right δ (1:ℝ);dsimp [ε] at ht;linarith
    rw [hfL hL]
    exact hNear _ _ ⟨mul_pos (by norm_num) t.2.1,by dsimp [ε] at ht;linarith [min_le_left δ (1:ℝ)]⟩
  have hHigh(O:Set ℂ)(ho:IsOpen O)(hGO:G j⊆O):∃ε>0,∀t:J,1-ε<(t:ℝ)→f t∈O:=by
    obtain ⟨δ,hδ,hNear⟩:=(A j).low O ho hGO
    let ε:=(min δ 1)/3
    refine ⟨ε,div_pos (lt_min hδ one_pos) (by norm_num),?_⟩
    intro t ht
    have hR:t∈R:=by dsimp [R];dsimp [ε] at ht;linarith [min_le_right δ (1:ℝ)]
    rw [hfR hR]
    exact hNear _ _ ⟨mul_pos (by norm_num) (sub_pos.2 t.2.2),by dsimp [ε] at ht;linarith [min_le_left δ (1:ℝ)]⟩
  have hβp:IsProperMap β:=actual_proper_open_tail β hβc (by
    intro D hD'
    let O:=(Subtype.val '' D: Set ℂ)ᶜ
    have hO:IsOpen O:=(hD'.image continuous_subtype_val).isClosed.isOpen_compl
    have hGO(k:ι):G k⊆O:=by
      rintro z hz ⟨w,hw,rfl⟩
      exact w.property (mem_iUnion.2 ⟨k,hz⟩)
    obtain ⟨ε,hε,hL⟩:=hLow O hO (hGO i)
    obtain ⟨η,hη,hR⟩:=hHigh O hO (hGO j)
    refine ⟨min ε η,lt_min hε hη,fun t ht hMem=>?_⟩
    have hF:f t∈O:=by
      rcases ht with ht|ht
      · exact hL t (ht.trans_le (min_le_left _ _))
      · exact hR t (by linarith [min_le_right ε η])
    exact hF ⟨β t,hMem,rfl⟩)
  have hRaw(u:I₀):f (middleAt u)=γ u:=by
    have ht:middleAt u∈M:=by dsimp [M,middleAt];constructor <;> linarith [u.2.1,u.2.2]
    rw [hfM ht]
    exact congrArg γ (middleAt_val u)
  have hLowInt(t:J)(ht:(t:ℝ)<1/3):f t∈W i:=by
    rw [hfL ht.le]
    exact ((A i).interior _ _ ⟨mul_pos (by norm_num) t.2.1,by linarith⟩).1
  have hHighInt(t:J)(ht:2/3<(t:ℝ)):f t∈W j:=by
    rw [hfR ht.le]
    exact ((A j).interior _ _ ⟨mul_pos (by norm_num) (sub_pos.2 t.2.2),by linarith⟩).1
  have hMidAvoid(t:J)(ht:t∈M)(k:ι):f t∉W k:=by
    rw [hfM ht]
    by_cases hU0:middleTime t=0
    · rw [show m t=γ 0 by dsimp [m];rw [hU0]]
      intro hz
      by_cases hk:k=i
      · exact h0.2 ((hWo i).interior_eq.symm ▸ (hk ▸ hz))
      · exact disjoint_left.1 (hD hk) (subset_closure hz) h0.1
    by_cases hU1:middleTime t=1
    · rw [show m t=γ 1 by dsimp [m];rw [hU1]]
      intro hz
      by_cases hk:k=j
      · exact h1.2 ((hWo j).interior_eq.symm ▸ (hk ▸ hz))
      · exact disjoint_left.1 (hD hk) (subset_closure hz) h1.1
    exact fun hz=>hMid _ hU0 hU1 k (subset_closure hz)
  have hMiddleVal(t:J)(ht:t∈M):(middleTime t:ℝ)=3*(t:ℝ)-1:=by
    unfold middleTime
    rw [projIcc_of_mem]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hβI:Injective β:=by
    intro t u he
    have hEq:f t=f u:=congrArg Subtype.val he
    have hSame:∀(t u:J),(t:ℝ)<1/3→2/3<(u:ℝ)→f t≠f u:=by
      intro x y hx hy hE
      by_cases hij:i=j
      · subst j
        have he':(A i).rad (s,3*(x:ℝ))=(A i).rad (v,3*(1-(y:ℝ))):=by
          rw [show f x=l x from hfL hx.le,show f y=r y from hfR hy.le] at hE
          exact hE
        obtain ⟨_,n,hn⟩:=(A i).fib _ _ _ _
          ⟨mul_pos (by norm_num) x.2.1,by linarith⟩
          ⟨mul_pos (by norm_num) (sub_pos.2 y.2.2),by linarith⟩ he'
        have hEnd:γ 0=γ 1:=hS.symm.trans ((A i).periodic s 1 ⟨one_pos,le_rfl⟩ n).symm |>.trans (by rw [←hn];exact hV)
        exact zero_ne_one (hInj hEnd)
      · exact disjoint_left.1 (hD hij) (subset_closure (hLowInt x hx)) (hE.symm ▸ subset_closure (hHighInt y hy))
    by_cases ht:(t:ℝ)<1/3
    · by_cases hu:(u:ℝ)<1/3
      · have he':(A i).rad (s,3*(t:ℝ))=(A i).rad (s,3*(u:ℝ)):=by rwa [hfL ht.le,hfL hu.le] at hEq
        have hh:=((A i).fib _ _ _ _ ⟨mul_pos (by norm_num) t.2.1,by linarith⟩
          ⟨mul_pos (by norm_num) u.2.1,by linarith⟩ he').1
        exact Subtype.ext (by linarith)
      · by_cases hu':2/3<(u:ℝ)
        · exact False.elim (hSame t u ht hu' hEq)
        · exact False.elim (hMidAvoid u ⟨le_of_not_gt hu,le_of_not_gt hu'⟩ i (hEq ▸ hLowInt t ht))
    · by_cases ht':2/3<(t:ℝ)
      · by_cases hu:(u:ℝ)<1/3
        · exact False.elim (hSame u t hu ht' hEq.symm)
        by_cases hu':2/3<(u:ℝ)
        · have he':(A j).rad (v,3*(1-(t:ℝ)))=(A j).rad (v,3*(1-(u:ℝ))):=by rwa [hfR ht'.le,hfR hu'.le] at hEq
          have hh:=((A j).fib _ _ _ _ ⟨mul_pos (by norm_num) (sub_pos.2 t.2.2),by linarith⟩
            ⟨mul_pos (by norm_num) (sub_pos.2 u.2.2),by linarith⟩ he').1
          exact Subtype.ext (by linarith)
        · exact False.elim (hMidAvoid u ⟨le_of_not_gt hu,le_of_not_gt hu'⟩ j (hEq ▸ hHighInt t ht'))
      · have htM:t∈M:=⟨le_of_not_gt ht,le_of_not_gt ht'⟩
        by_cases hu:(u:ℝ)<1/3
        · exact False.elim (hMidAvoid t htM i (hEq.symm ▸ hLowInt u hu))
        by_cases hu':2/3<(u:ℝ)
        · exact False.elim (hMidAvoid t htM j (hEq.symm ▸ hHighInt u hu'))
        · have huM:u∈M:=⟨le_of_not_gt hu,le_of_not_gt hu'⟩
          rw [hfM htM,hfM huM] at hEq
          have hh:=congrArg Subtype.val (hInj hEq)
          rw [hMiddleVal t htM,hMiddleVal u huM] at hh
          exact Subtype.ext (by linarith)
  refine ⟨⟨β,hβc,hβp,hβI,hRaw,hStart,hFinish,hLow,hHigh⟩,s,v,hS,hV,?_,?_,?_⟩
  · intro t ht;exact hfL ht
  · intro t ht;exact hfR ht
  · intro t ht ht';exact hfM ⟨ht,ht'⟩

include A hWo hD hG h0 h1 hMid hInj in
theorem actual_attached_source_block:Nonempty (Attached W G i j γ):=by
  obtain ⟨S,_⟩:=actual_radial_attached_source_block W G A γ hWo hD hG h0 h1 hMid hInj
  exact ⟨S⟩
end GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
