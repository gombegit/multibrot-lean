/- Exact marked physical reference hosts, with preserved literal
physical concatenation and exact initial ordinary mark.

Private general-degree Multibrot AL6.6. Concatenate the actual
lower collar tail, actual simultaneous avoiding lifted middle,
and true second-flower lower tail transported to the exact same
far ideal line. The resulting physical continuous path is a
representative of the ORIGINAL whole flower class and avoids
all the prescribed obstacles. Both physical endpoints are actual
landings; the universal ideal endpoints retain the marked sheet.
-/
module
public import GeneralMultibrot.ActualDLH4ReferenceHostClass
public import GeneralMultibrot.CanonicalActualFarCollarTail
public import GeneralMultibrot.ActualDLH4HostReferenceTail
public import GeneralMultibrot.CanonicalActualProperSimultaneousMiddle

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualFarCollarTail
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000

theorem actual_H4_marked_host_completion_exact {ι:Type*}{Y D:Set ℂ}{N:ι → Filter ℂ}{P:ι → ℂ → ℂ}{h:ι → ℝ}
    (H:Sys Y N P h)(a:Arc P h){u v:S (h a.e)}(γ:Path u v)
    (hγ:∀t,P a.e (γ t)∈D)
    {x y:ℝ}{p q:ℂ}
    (α:Path (x:ℂ) u.1)(αP:Path p (P a.e u))
    (hα:∀t:I,0<t → α t∈S (h a.e) ∧ αP t∈D ∧ P a.e (α t)=αP t)
    (β:Path (y:ℂ) (a.T v))(βP:Path q (P a.f (a.T v)))
    (hβ:∀t:I,0<t → β t∈S (h a.f) ∧ βP t∈D ∧ P a.f (β t)=βP t):
    ∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,ζ.path 0=(x:ℂ)∧
      ∃ξ:Path p q,ξ=(αP.trans (γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn))).trans
        (βP.cast rfl (a.L.c v v.2).symm).symm∧
      (∀t∈Ioo (0:I) 1,ξ t∈D ∧ P a.e (ζ.path t)=ξ t)∧
      (∀t:I,ζ.path ⟨(t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩=α t)∧
      (∀t:I,ζ.path ⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩=γ t)∧
      (∀t:I,0<t → a.T (ζ.path ⟨1-(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩)=β t):=by
  obtain ⟨r,hr,η,hη⟩:=actual_far_collar_tail H a β (fun t ht=>(hβ t ht).1)
  have hηEq:∀t∈Ioc (0:I) 1,η t=a.T' (β t):=(H.af a.e).uniq isPreconnected_Ioc
    η.continuous.continuousOn (a.L.d'.continuousOn.comp β.continuous.continuousOn
      (fun t ht=>(hβ t ht.1).1)) (fun t ht=>(hη t ht.1).1)
    (fun t ht=>((hη t ht.1).2).trans (a.L.symm.c _ (hβ t ht.1).1).symm)
    (show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩) (by rw [η.target,β.target])
  let η':Path ((r:ℂ)+h a.e*Complex.I) v.1:=η.cast rfl (a.L.l v v.2).symm
  let βP':Path q (P a.e v):=βP.cast rfl (a.L.c v v.2).symm
  let μ:Path u.1 v.1:=γ.map continuous_subtype_val
  let μP:Path (P a.e u) (P a.e v):=γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn)
  let ζ₀:Path (x:ℂ) ((r:ℂ)+h a.e*Complex.I):=(α.trans μ).trans η'.symm
  let ξ:Path p q:=(αP.trans μP).trans βP'.symm
  have hWhole(t:I)(ht:t∈Ioo (0:I) 1):ζ₀ t∈S (h a.e) ∧ ξ t∈D ∧ P a.e (ζ₀ t)=ξ t:=by
    change ((α.trans μ).trans η'.symm) t∈S (h a.e) ∧ ((αP.trans μP).trans βP'.symm) t∈D∧
      P a.e (((α.trans μ).trans η'.symm) t)=((αP.trans μP).trans βP'.symm) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with he
    · rw [Path.trans_apply,Path.trans_apply]
      split_ifs with he'
      · have htp:(0:ℝ)<(t:ℝ):=ht.1
        exact hα _ (by change 0<2*(2*(t:ℝ));positivity)
      · exact ⟨(γ _).2,hγ _,rfl⟩
    · have ht1:(t:ℝ)<1:=ht.2
      have hr0:0 ≤ 2*(t:ℝ)-1:=by linarith [lt_of_not_ge he]
      have hr1:2*(t:ℝ)-1 ≤ 1:=by linarith
      let s:I:=unitInterval.symm ⟨2*(t:ℝ)-1,hr0,hr1⟩
      have hs:0<s:=by change 0<1-(2*(t:ℝ)-1);linarith
      exact ⟨(hη s hs).1,(hβ s hs).2.1,(hη s hs).2.trans (hβ s hs).2.2⟩
  let ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=⟨ζ₀.toContinuousMap,fun t ht=>(hWhole t ht).1,
    ⟨mem_univ _,by change (ζ₀ 0).im=0;rw [ζ₀.source];simp⟩,
    ⟨by change (ζ₀ 1).re∈a.J;rw [ζ₀.target];simpa using hr,by change (ζ₀ 1).im=h a.e;rw [ζ₀.target];simp⟩⟩
  refine ⟨ζ,ζ₀.source,ξ,rfl,fun t ht=>(hWhole t ht).2,?_,?_,?_⟩
  · intro t
    let v:I:=⟨(t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩
    change ζ₀ v=α t
    have hv:(v:ℝ) ≤ 1/2:=by dsimp [v];linarith [t.2.2]
    have hv':2*(v:ℝ) ≤ 1/2:=by dsimp [v];linarith [t.2.2]
    rw [show ζ₀=(α.trans μ).trans η'.symm from rfl,Path.trans_apply,dif_pos hv,Path.trans_apply,dif_pos hv']
    have he:(⟨2*(2*(v:ℝ)),by constructor <;> linarith [v.2.1,hv']⟩:I)=t:=Subtype.ext (by dsimp [v];ring)
    rw [he]
  · intro t
    let v:I:=⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩
    change ζ₀ v=(γ t:ℂ)
    have hv:(v:ℝ) ≤ 1/2:=by dsimp [v];linarith [t.2.2]
    rw [show ζ₀=(α.trans μ).trans η'.symm from rfl,Path.trans_apply,dif_pos hv,Path.trans_apply]
    by_cases ht:t=0
    · subst t
      rw [dif_pos (by dsimp [v];norm_num)]
      have he:(⟨2*(2*(v:ℝ)),by dsimp [v];norm_num,by dsimp [v];norm_num⟩:I)=1:=Subtype.ext (by dsimp [v];norm_num)
      rw [he,α.target,γ.source]
    · have htp:0<(t:ℝ):=lt_of_le_of_ne t.2.1 (fun he=>ht (Subtype.ext he.symm))
      have hnot:¬2*(v:ℝ) ≤ 1/2:=by dsimp [v];linarith
      rw [dif_neg hnot]
      have he:(⟨2*(2*(v:ℝ))-1,by dsimp [v];linarith [t.2.1],by dsimp [v];linarith [t.2.2]⟩:I)=t:=Subtype.ext (by dsimp [v];ring)
      rw [he]
      rfl
  · intro t ht
    let v:I:=⟨1-(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
    change a.T (ζ₀ v)=β t
    by_cases ht1:t=1
    · subst t
      rw [show ζ₀=(α.trans μ).trans η'.symm from rfl,Path.trans_apply,dif_pos (by dsimp [v];norm_num),
        Path.trans_apply,dif_neg (by dsimp [v];norm_num)]
      have he:(⟨2*(2*(v:ℝ))-1,by dsimp [v];norm_num,by dsimp [v];norm_num⟩:I)=1:=Subtype.ext (by dsimp [v];norm_num)
      rw [he,μ.target,β.target]
    · have ht1':(t:ℝ)<1:=lt_of_le_of_ne t.2.2 (fun he=>ht1 (Subtype.ext he))
      have hv:¬(v:ℝ) ≤ 1/2:=by dsimp [v];linarith
      rw [show ζ₀=(α.trans μ).trans η'.symm from rfl,Path.trans_apply,dif_neg hv]
      have he:unitInterval.symm (⟨2*(v:ℝ)-1,by dsimp [v];linarith [t.2.2],by dsimp [v];linarith [t.2.1]⟩:I)=t:=
        Subtype.ext (by dsimp [v];ring)
      change a.T (η' (unitInterval.symm _))=β t
      rw [he]
      change a.T (η t)=β t
      rw [hηEq _ ⟨ht,t.2.2⟩,a.L.r _ (hβ _ ht).1]


end GeneralMultibrot.ActualDLRealAttachment
