/- Exact original project PHom refl/symm/trans proof body from
ActualPrimitiveSegmentClassChain.lean, relocated solely for a light
isolated import cone. The mathematics and all physical compact-preimage
checks are unchanged; the original namespace is not redefined. -/
module
public import GeneralMultibrot.RouteArcCountB
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteArcCount
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePHomJoinRecovery
set_option maxHeartbeats 2500000
local notation "I"=>unitInterval
local notation "J"=>Set.Ioo (0:ℝ) 1
variable {Y:Type}[TopologicalSpace Y][T2Space Y][CompactlyCoherentSpace Y]

theorem phom_refl {α:J→Y}(hp:IsProperMap α):PHom α α:=by
  let F:I×J→Y:=α∘Prod.snd
  have hF:IsProperMap F:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hp.continuous.comp continuous_snd,fun K hK=>?_⟩
    have he:F ⁻¹' K=(univ:Set I)×ˢ(α ⁻¹' K):=by ext q;simp [F]
    rw [he]
    exact isCompact_univ.prod (hp.isCompact_preimage hK)
  exact ⟨F,hF,fun _=>rfl,fun _=>rfl⟩

theorem phom_symm {α β:J→Y}(h:PHom α β):PHom β α:=by
  obtain ⟨F,hF,h0,h1⟩:=h
  let R:I×J≃ₜI×J:=unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl J)
  refine ⟨F∘R,hF.comp R.isProperMap,?_,?_⟩
  · intro t;change F (unitInterval.symm 0,t)=β t;simpa using h1 t
  · intro t;change F (unitInterval.symm 1,t)=α t;simpa using h0 t

theorem phom_trans {α β γ:J→Y}(hα:PHom α β)(hβ:PHom β γ):PHom α γ:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hα
  obtain ⟨G,hG,hG0,hG1⟩:=hβ
  let u:I→I:=fun s=>⟨min 1 (2*(s:ℝ)),le_min zero_le_one (mul_nonneg (by norm_num) s.2.1),min_le_left _ _⟩
  let v:I→I:=fun s=>⟨max 0 (2*(s:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith [s.2.2])⟩
  have hu:Continuous u:=by unfold u;fun_prop
  have hv:Continuous v:=by unfold v;fun_prop
  let A:Set (I×J):={q|(q.1:ℝ)≤1/2}
  let B:Set (I×J):={q|1/2≤(q.1:ℝ)}
  have hAc:IsClosed A:=isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
  have hBc:IsClosed B:=isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
  let F':I×J→Y:=fun q=>F (u q.1,q.2)
  let G':I×J→Y:=fun q=>G (v q.1,q.2)
  have hFc:Continuous F':=hF.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  have hGc:Continuous G':=hG.continuous.comp ((hv.comp continuous_fst).prodMk continuous_snd)
  let H:=A.piecewise F' G'
  have hH_A:EqOn H F' A:=fun q hq=>piecewise_eq_of_mem _ _ _ hq
  have hH_B:EqOn H G' B:=by
    intro q hq
    by_cases ha:q∈A
    · rw [hH_A ha]
      have he:(q.1:ℝ)=1/2:=le_antisymm ha hq
      have hU:u q.1=1:=Subtype.ext (by simp [u,he])
      have hV:v q.1=0:=Subtype.ext (by simp [v,he])
      change F (u q.1,q.2)=G (v q.1,q.2)
      rw [hU,hV,hF1,hG0]
    · exact piecewise_eq_of_notMem _ _ _ ha
  have hCover:A∪B=univ:=by
    ext q;change ((q.1:ℝ)≤1/2∨1/2≤(q.1:ℝ))↔True
    exact ⟨fun _=>trivial,fun _=>le_total _ _⟩
  have hHc:Continuous H:=by
    apply continuousOn_univ.1
    rw [←hCover]
    exact ContinuousOn.union_of_isClosed (hFc.continuousOn.congr hH_A) (hGc.continuousOn.congr hH_B) hAc hBc
  let m:I×J→I×J:=fun q=>(⟨(q.1:ℝ)/2,by linarith [q.1.2.1],by linarith [q.1.2.2]⟩,q.2)
  let n:I×J→I×J:=fun q=>(⟨((q.1:ℝ)+1)/2,by linarith [q.1.2.1],by linarith [q.1.2.2]⟩,q.2)
  have hm:Continuous m:=by unfold m;fun_prop
  have hn:Continuous n:=by unfold n;fun_prop
  have hHm(q:I×J):H (m q)=F q:=by
    have hqm:m q∈A:=by change (q.1:ℝ)/2≤1/2;linarith [q.1.2.2]
    rw [hH_A hqm]
    have he:u (m q).1=q.1:=Subtype.ext (by change min 1 (2*((q.1:ℝ)/2))=(q.1:ℝ);rw [show 2*((q.1:ℝ)/2)=(q.1:ℝ) by ring,min_eq_right q.1.2.2])
    change F (u (m q).1,q.2)=F q
    rw [he]
  have hHn(q:I×J):H (n q)=G q:=by
    have hqn:n q∈B:=by change 1/2≤((q.1:ℝ)+1)/2;linarith [q.1.2.1]
    rw [hH_B hqn]
    have he:v (n q).1=q.1:=Subtype.ext (by change max 0 (2*(((q.1:ℝ)+1)/2)-1)=(q.1:ℝ);rw [show 2*(((q.1:ℝ)+1)/2)-1=(q.1:ℝ) by ring,max_eq_right q.1.2.1])
    change G (v (n q).1,q.2)=G q
    rw [he]
  have hHp:IsProperMap H:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hHc,fun K hK=>?_⟩
    have hEq:H ⁻¹' K=m '' (F ⁻¹' K)∪n '' (G ⁻¹' K):=by
      ext q
      constructor
      · intro hq
        by_cases hA:q∈A
        · left
          let t: I×J:=(u q.1,q.2)
          have ht:F t∈K:=by change H q∈K at hq;rw [hH_A hA] at hq;exact hq
          have hM:m t=q:=by
            apply Prod.ext
            · apply Subtype.ext
              change (min 1 (2*(q.1:ℝ)))/2=(q.1:ℝ)
              rw [min_eq_right (by change (q.1:ℝ)≤1/2 at hA;linarith)]
              ring
            · rfl
          exact ⟨t,ht,hM⟩
        · right
          have hB:q∈B:=by change ¬(q.1:ℝ)≤1/2 at hA;exact (lt_of_not_ge hA).le
          let t:I×J:=(v q.1,q.2)
          have ht:G t∈K:=by change H q∈K at hq;rw [hH_B hB] at hq;exact hq
          have hN:n t=q:=by
            apply Prod.ext
            · apply Subtype.ext
              change (max 0 (2*(q.1:ℝ)-1)+1)/2=(q.1:ℝ)
              rw [max_eq_right (by change 1/2≤(q.1:ℝ) at hB;linarith)]
              ring
            · rfl
          exact ⟨t,ht,hN⟩
      · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
        · change H (m t)∈K;rw [hHm];exact ht
        · change H (n t)∈K;rw [hHn];exact ht
    rw [hEq]
    exact ((hF.isCompact_preimage hK).image hm).union ((hG.isCompact_preimage hK).image hn)
  refine ⟨H,hHp,?_,?_⟩
  · intro t
    have he:m (0,t)=(0,t):=by apply Prod.ext;exact Subtype.ext (by norm_num [m]);rfl
    rw [←he,hHm,hF0]
  · intro t
    have he:n (1,t)=(1,t):=by apply Prod.ext;exact Subtype.ext (by norm_num [n]);rfl
    rw [←he,hHn,hG1]

end GeneralMultibrot.ActualPrimitivePHomJoinRecovery
#print axioms GeneralMultibrot.ActualPrimitivePHomJoinRecovery.phom_trans
#print axioms GeneralMultibrot.ActualPrimitivePHomJoinRecovery.phom_symm
