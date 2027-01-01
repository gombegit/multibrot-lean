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

/-- True completed avoiding representative from its two actual
landed collar tails and a chosen finite canonical path. -/
theorem actual_H4_marked_host_completion {ι:Type*}{Y D:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){u v:S (h a.e)}(γ:Path u v)
    (hγ:∀t,P a.e (γ t)∈D)
    {x y:ℝ}{p q:ℂ}
    (α:Path (x:ℂ) u.1)(αP:Path p (P a.e u))
    (hα:∀t:I,0<t→α t∈S (h a.e)∧αP t∈D∧P a.e (α t)=αP t)
    (β:Path (y:ℂ) (a.T v))(βP:Path q (P a.f (a.T v)))
    (hβ:∀t:I,0<t→β t∈S (h a.f)∧βP t∈D∧P a.f (β t)=βP t):
    ∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,ζ.path 0=(x:ℂ)∧
      ∃ξ:Path p q,ξ=(αP.trans (γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn))).trans
        (βP.cast rfl (a.L.c v v.2).symm).symm∧
      ∀t∈Ioo (0:I) 1,ξ t∈D∧P a.e (ζ.path t)=ξ t:=by
  obtain ⟨r,hr,η,hη⟩:=actual_far_collar_tail H a β (fun t ht=>(hβ t ht).1)
  let η':Path ((r:ℂ)+h a.e*Complex.I) v.1:=η.cast rfl (a.L.l v v.2).symm
  let βP':Path q (P a.e v):=βP.cast rfl (a.L.c v v.2).symm
  let μ:Path u.1 v.1:=γ.map continuous_subtype_val
  let μP:Path (P a.e u) (P a.e v):=γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn)
  let ζ₀:Path (x:ℂ) ((r:ℂ)+h a.e*Complex.I):=(α.trans μ).trans η'.symm
  let ξ:Path p q:=(αP.trans μP).trans βP'.symm
  have hWhole(t:I)(ht:t∈Ioo (0:I) 1):ζ₀ t∈S (h a.e)∧ξ t∈D∧P a.e (ζ₀ t)=ξ t:=by
    change ((α.trans μ).trans η'.symm) t∈S (h a.e)∧((αP.trans μP).trans βP'.symm) t∈D∧
      P a.e (((α.trans μ).trans η'.symm) t)=((αP.trans μP).trans βP'.symm) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with he
    · rw [Path.trans_apply,Path.trans_apply]
      split_ifs with he'
      · have htp:(0:ℝ)<(t:ℝ):=ht.1
        exact hα _ (by change 0<2*(2*(t:ℝ));positivity)
      · exact ⟨(γ _).2,hγ _,rfl⟩
    · have ht1:(t:ℝ)<1:=ht.2
      have hr0:0≤2*(t:ℝ)-1:=by linarith [lt_of_not_ge he]
      have hr1:2*(t:ℝ)-1≤1:=by linarith
      let s:I:=unitInterval.symm ⟨2*(t:ℝ)-1,hr0,hr1⟩
      have hs:0<s:=by change 0<1-(2*(t:ℝ)-1);linarith
      exact ⟨(hη s hs).1,(hβ s hs).2.1,(hη s hs).2.trans (hβ s hs).2.2⟩
  let ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=⟨ζ₀.toContinuousMap,fun t ht=>(hWhole t ht).1,
    ⟨mem_univ _,by change (ζ₀ 0).im=0;rw [ζ₀.source];simp⟩,
    ⟨by change (ζ₀ 1).re∈a.J;rw [ζ₀.target];simpa using hr,by change (ζ₀ 1).im=h a.e;rw [ζ₀.target];simp⟩⟩
  exact ⟨ζ,ζ₀.source,ξ,rfl,fun t ht=>(hWhole t ht).2⟩


/-- A chosen true nontrivial canonical class admits a reference
with any prescribed genuine accessible host rays, provided the
physical tails reach the already chosen middle connectors within
those actual one-hole hosts. Endpoint paths may wind: their exact
decks are pinned by their existing terminal lifts. -/
theorem actual_H4_reference_class_from_host_paths {ι:Type*}{Y U V K T:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(a:Arc P h)
    (hU:IsOpen U)(hV:IsOpen V)(hK:IsCompact K)(hT:IsCompact T)
    (A:RingCoordinates U K)(B:RingCoordinates V T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (E₀:EndTransport A.P (P a.e) id A.h (h a.e))(E₁:EndTransport B.P (P a.f) id B.h (h a.f))
    {u v:S (h a.e)}(γ:Path u v){w z:ℂ}(hw:w∈S A.h)(hz:z∈S B.h)
    (hU0:E₀.T w=u)(hU1:E₁.T z=a.T v)
    {p q:ℂ}(Γ₀:Path p (A.P w))(Γ₁:Path q (B.P z))(hp:p∈K)(hq:q∈T)
    (hΓ₀:∀t:I,0<t→Γ₀ t∈U\K)(hΓ₁:∀t:I,0<t→Γ₁ t∈V\T)
    {q₀ q₁:ℂ}(hq₀:‖q₀‖=1)(hq₁:‖q₁‖=1)
    (hPhase₀:Tendsto (A.theta∘Γ₀.extend) (𝓝[>] (0:ℝ)) (𝓝 q₀))
    (hPhase₁:Tendsto (B.theta∘Γ₁.extend) (𝓝[>] (0:ℝ)) (𝓝 q₁)):
    ∃x:ℝ,RA.axisPhase x=q₀∧∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ζ.path 0=(E₀.k x:ℂ)∧∃ξ:Path p q,
      (∀t∈Ioo (0:I) 1,P a.e (ζ.path t)=ξ t)∧
      ∃(hP₀:P a.e u=A.P w)(hP₁:P a.e v=B.P z),
        ξ=((Γ₀.cast rfl hP₀).trans (γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn))).trans
          (Γ₁.cast rfl hP₁).symm:=by
  obtain ⟨x,hx,α,hα⟩:=actual_H4_host_tail_to_mark hU hK A RA (H.af a.e) E₀ hw Γ₀ hp hΓ₀ hq₀ hPhase₀
  obtain ⟨y,hy,β,hβ⟩:=actual_H4_host_tail_to_mark hV hT B RB (H.af a.f) E₁ hz Γ₁ hq hΓ₁ hq₁ hPhase₁
  let α':Path (E₀.k x:ℂ) u.1:=α.cast rfl hU0.symm
  let β':Path (E₁.k y:ℂ) (a.T v):=β.cast rfl hU1.symm
  have hP₀:P a.e u=A.P w:=by rw [←hU0,E₀.c _ hw];rfl
  have hP₁:P a.f (a.T v)=B.P z:=by rw [←hU1,E₁.c _ hz];rfl
  let Γ₀':Path p (P a.e u):=Γ₀.cast rfl hP₀
  let Γ₁':Path q (P a.f (a.T v)):=Γ₁.cast rfl hP₁
  have hα':∀t:I,0<t→α' t∈S (h a.e)∧Γ₀' t∈univ∧P a.e (α' t)=Γ₀' t:=
    fun t ht=>⟨(hα t ht).1,mem_univ _,(hα t ht).2⟩
  have hβ':∀t:I,0<t→β' t∈S (h a.f)∧Γ₁' t∈univ∧P a.f (β' t)=Γ₁' t:=
    fun t ht=>⟨(hβ t ht).1,mem_univ _,(hβ t ht).2⟩
  obtain ⟨ζ,hζ,ξ,hConcat,hξ⟩:=actual_H4_marked_host_completion H a γ (D:=univ) (fun _=>mem_univ _)
    α' Γ₀' hα' β' Γ₁' hβ'
  exact ⟨x,hx,ζ,hζ,ξ,fun t ht=>(hξ t ht).2,hP₀,(a.L.c v v.2).symm.trans hP₁,hConcat⟩

end GeneralMultibrot.ActualDLRealAttachment
