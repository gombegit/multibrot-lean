/- Move the base of a genuine completed access along its actual
upper curve, then restore the start by retaining that upper
arc. This is a proper fixed-end class, even when the landing
point is itself removed. The argument never discards the
upper deck/angle displacement. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassOperations
@[expose] public section
noncomputable section
open Set Topology Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_moving_base_landed_arc_class {O:Set ℂ}{a:ℝ}(ha:0<a)
    {H:ℝ×ℝ→ℂ}(hC:ContinuousOn H (I₁×ˢIcc 0 a))
    (hM:MapsTo H (I₁×ˢIoc 0 a) O)
    {x:ℂ}(hEnd:∀s∈I₁,H (s,0)=x):
    let γ:=fun t:ℝ=>H (0,a*(1-t))
    let η:=fun t:ℝ=>H (1,a*(1-t))
    let r:=fun t:ℝ=>H (t,a)
    Lnd O γ (join r η):=by
  intro γ η r
  have hA(t:ℝ)(ht:t∈I₁):a*(1-t)∈Icc 0 a:=⟨by nlinarith[ht.2],by nlinarith[ht.1]⟩
  have hA₀(t:ℝ)(ht:t∈I₀):a*(1-t)∈Ioc 0 a:=⟨mul_pos ha (sub_pos.2 ht.2),by nlinarith[ht.1]⟩
  have hγC:ContinuousOn γ I₁:=hC.comp (by fun_prop) (fun t ht=>⟨zI,hA t ht⟩)
  have hγM:MapsTo γ I₀ O:=fun t ht=>hM ⟨zI,hA₀ t ht⟩
  let ρ:=fun t:ℝ=>max 0 (2*t-1)
  have hρc:Continuous ρ:=by dsimp[ρ];fun_prop
  have hρm:MapsTo ρ I₁ I₁:=fun t ht=>⟨le_max_left _ _,max_le zero_le_one (by linarith[ht.2])⟩
  have hρm₀:MapsTo ρ I₀ I₀:=fun t ht=>⟨le_max_left _ _,max_lt zero_lt_one (by linarith[ht.2])⟩
  have hReparam:Lnd O γ (join (fun _=>γ 0) γ):=by
    have h:=Lnd.reparam hγC hγM continuousOn_id hρc.continuousOn (mapsTo_id _) hρm
      (mapsTo_id _) hρm₀ (by norm_num[ρ]) (by norm_num[ρ])
    apply h.congr (fun _ _=>rfl)
    intro t ht
    by_cases he:t≤1/2
    · simp only[Function.comp_apply,join,he,ite_true,ρ]
      rw[max_eq_left (by linarith)]
    · simp only[Function.comp_apply,join,he,ite_false,ρ]
      rw[max_eq_right (by linarith)]
  let K:=fun q:ℝ×ℝ=>if q.2≤1/2 then H (2*q.1*q.2,a) else H (q.1,a*(2-2*q.2))
  let U:=I₁×ˢIcc (0:ℝ) (1/2)
  let V:=I₁×ˢIcc (1/2:ℝ) 1
  have hUV:I₁×ˢI₁=U∪V:=by dsimp[U,V];rw[←prod_union,Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hL:MapsTo (fun q:ℝ×ℝ=>(2*q.1*q.2,a)) U (I₁×ˢIcc 0 a):=by
    intro q hq
    exact ⟨⟨mul_nonneg (mul_nonneg (by norm_num) hq.1.1) hq.2.1,by nlinarith[hq.1.2,hq.2.2,mul_nonneg hq.1.1 (sub_nonneg.2 hq.2.2)]⟩,ha.le,le_rfl⟩
  have hR:MapsTo (fun q:ℝ×ℝ=>(q.1,a*(2-2*q.2))) V (I₁×ˢIcc 0 a):=by
    intro q hq
    exact ⟨hq.1,by nlinarith[hq.2.2],by nlinarith[hq.2.1]⟩
  have hK:ContinuousOn K (I₁×ˢI₁):=by
    rw[hUV]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · exact (hC.comp (by fun_prop) hL).congr (fun q hq=>if_pos hq.2.2)
    · refine (hC.comp (by fun_prop) hR).congr (fun q hq=>?_)
      rcases hq.2.1.eq_or_lt with he|he
      · have e:q.2=1/2:=he.symm
        dsimp[K]
        rw[e,if_pos le_rfl]
        congr 1 <;> congr 1 <;> ring
      · exact if_neg (not_le.2 he)
  have hClass:Lnd O (join (fun _=>γ 0) γ) (join r η):=by
    refine ⟨K,hK,?_,?_,?_⟩
    · intro q hq
      dsimp[K]
      split_ifs with h
      · apply hM
        exact ⟨⟨mul_nonneg (mul_nonneg (by norm_num) hq.1.1) hq.2.1,by nlinarith[hq.1.2,h,mul_nonneg hq.1.1 (sub_nonneg.2 h)]⟩,ha,le_rfl⟩
      · apply hM
        exact ⟨hq.1,mul_pos ha (by linarith[hq.2.2]),by nlinarith⟩
    · intro t ht
      by_cases e:t≤1/2
      · simp only[K,join,e,ite_true,γ,r,mul_zero,zero_mul,sub_zero,mul_one,Prod.fst,Prod.snd,and_self]
      · simp only[K,join,e,ite_false,γ,η,Prod.fst,Prod.snd]
        constructor <;> congr 1 <;> congr 1 <;> ring
    · intro s hs
      constructor
      · simp[K,join,γ]
      · norm_num[K,join,γ]
        exact (hEnd s hs).trans (hEnd 0 zI).symm
  exact hReparam.trans hClass

end GeneralMultibrot.ActualB13LandedPathClass
