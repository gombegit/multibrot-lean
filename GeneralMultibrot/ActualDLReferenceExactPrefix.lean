/- Replace the near tail of one actual canonical star reference,
through its selected whole-star inverse lift. Keep the exact
whole reference class and the literal lifted initial interval.
The new physical reference can be chosen by the actual normalized
interior arm; the ending part remains the already calibrated
canonical representative. -/
module
public import GeneralMultibrot.ActualDLReferenceStarConnectors
public import GeneralMultibrot.ActualDLH4HostReferenceTail

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRoofDeckUniqueness
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2400000

/-- For a specified actual whole-star lift, the true selected
old lower host component is pinned by a single original interior
anchor. Every point in the actual host-star intersection lifts
into that very component. -/
theorem actual_H4_selected_star_host_lift {ι:Type*}{Y D W:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){e:ι}
    (hW:IsOpen W)(hWY:W⊆Y)(hC:IsPreconnected (D∩W))
    {Q:ℂ→ℂ}{r:ℝ}{M:Filter ℂ}(B:AF W M Q r)
    (E:EndTransport Q (P e) id r (h e))
    {L:ℂ→ℂ}(Lc:ContinuousOn L D)(Lm:MapsTo L D (S (h e)))(Lp:∀z∈D,P e (L z)=z)
    {w:ℂ}(hw:w∈S r){z:ℂ}(hz:z∈D∩W)(hAnchor:L z=E.T w):
    ∀x∈D∩W,∃v∈S r,E.T v=L x∧Q v=x:=by
  have hMap:L '' (D∩W)⊆S (h e)∩(P e)⁻¹'W:=by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨Lm hv.1,by change P e (L v)∈W;rw [Lp _ hv.1];exact hv.2⟩
  have hRange: L '' (D∩W)⊆connectedComponentIn (S (h e)∩(P e)⁻¹'W) (L z):=
    (hC.image _ (Lc.mono inter_subset_left)).subset_connectedComponentIn (mem_image_of_mem _ hz) hMap
  rw [hAnchor,actual_whole_collar_component H B hW hWY E.d.continuousOn E.m
    (fun w hw=>E.c w hw) w hw] at hRange
  intro x hx
  obtain ⟨v,hv,he⟩:=hRange (mem_image_of_mem _ hx)
  exact ⟨v,hv,he,(E.c _ hv).symm.trans (by rw [he,Lp _ hx.1])⟩

/-- The replacement proper reference has the EXACT original
far end class and literal initial path: at parameter t/4 the
selected universal value is the actual lifted new tail. The
whole finite middle follows the same selected true star lift. -/
theorem actual_H4_replace_reference_prefix {ι:Type*}{Y D U K:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(a:Arc P h)
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)(E:EndTransport A.P (P a.e) id A.h (h a.e))
    {L:ℂ→ℂ}(Lc:ContinuousOn L D)(Lm:MapsTo L D (S (h a.e)))
    (Lp:∀z∈D,P a.e (L z)=z)
    (ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)(ξ:C(I,ℂ))
    (hξ:∀t∈Ioo (0:I) 1,ξ t∈D∧L (ξ t)=ζ.path t)
    {s:I}(hs:s∈Ioo (0:I) 1)
    {p x:ℂ}{w:ℂ}(hw:w∈S A.h)(hP:A.P w=x)(hW:E.T w=L x)
    (Γ:Path p x)(hp:p∈K)(hΓ:∀t:I,0<t→Γ t∈U\K)
    {q:ℂ}(hq:‖q‖=1)(hPhase:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 q))
    (ρ:Path x (ξ s))(hρ:∀t:I,ρ t∈D):
    ∃u:ℝ,R.axisPhase u=q∧∃ζ':ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ζ'.path 0=(E.k u:ℂ)∧
      (∀t:I,0<t→P a.e (ζ'.path ⟨(t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩)=Γ t)∧
      ζ'.path ⟨1/4,by norm_num,by norm_num⟩=L x∧
      (∀t:I,ζ'.path ⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩=L (ρ t)):=by
  let Γ' :Path p (A.P w):=Γ.cast rfl hP
  obtain ⟨u,hu,α,hα⟩:=actual_H4_host_tail_to_mark hU hK A R (H.af a.e) E hw Γ' hp
    (fun t ht=>hΓ t ht) hq hPhase
  let α':Path (E.k u:ℂ) (L x):=α.cast rfl hW.symm
  let β₀:Path (L x) (L (ξ s)):=
    {toFun:=fun t=>L (ρ t)
     continuous_toFun:=Lc.comp_continuous ρ.continuous hρ
     source':=by rw [ρ.source]
     target':=by rw [ρ.target]}
  let β:Path (L x) (ζ.path s):=β₀.cast rfl (hξ s hs).2.symm
  let γ:Path (ζ.path s) (ζ.path 1):=(actualProperPath ζ).subpath s 1
  let π:Path (E.k u:ℂ) (ζ.path 1):=(α'.trans β).trans γ
  have hβ(t:I):β t∈S (h a.e):=Lm (hρ t)
  have hγ(t:I)(ht:t<1):γ t∈S (h a.e):=by
    have hs0:0<(s:ℝ):=hs.1
    have hs1:(s:ℝ)<1:=hs.2
    have ht1:(t:ℝ)<1:=ht
    change ζ.path (Icc.convexComb s 1 t)∈S (h a.e)
    apply ζ.interior
    constructor
    · change 0<((Icc.convexComb s 1 t:I):ℝ)
      have h:0<(1-(t:ℝ))*(s:ℝ)+(t:ℝ):=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hs0) t.2.1
      simpa [Icc.coe_convexComb] using h
    · change ((Icc.convexComb s 1 t:I):ℝ)<1
      have h:(1-(t:ℝ))*(s:ℝ)+(t:ℝ)<1:=by
        nlinarith [mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ht1)]
      simpa [Icc.coe_convexComb] using h
  have hπ(t:I)(ht:t∈Ioo (0:I) 1):π t∈S (h a.e):=by
    have ht0:0<(t:ℝ):=ht.1
    have ht1:(t:ℝ)<1:=ht.2
    unfold π
    rw [Path.trans_apply]
    split_ifs with he
    · rw [Path.trans_apply]
      split_ifs
      · exact (hα _ (by change 0<2*(2*(t:ℝ));linarith [ht0])).1
      · exact hβ _
    · exact hγ _ (by change 2*(t:ℝ)-1<1;linarith [ht1])
  let ζ':ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=
    ⟨π.toContinuousMap,hπ,by change (π 0).re∈univ∧(π 0).im=0;rw [π.source];simp,
      by change (π 1).re∈a.J∧(π 1).im=h a.e;rw [π.target];exact ζ.finish⟩
  refine ⟨u,hu,ζ',π.source,?_,?_,?_⟩
  · intro t ht
    let v:I:=⟨(t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩
    change P a.e (π v)=Γ t
    have hv:(v:ℝ)≤1/2:=by dsimp [v];linarith [t.2.2]
    rw [show π=(α'.trans β).trans γ from rfl,Path.trans_apply,dif_pos hv,Path.trans_apply]
    have hv':2*(v:ℝ)≤1/2:=by dsimp [v];linarith [t.2.2]
    rw [dif_pos hv']
    have he:(⟨2*(2*(v:ℝ)),by constructor <;> linarith [v.2.1,hv']⟩:I)=t:=Subtype.ext (by dsimp [v];ring)
    rw [he]
    exact (hα t ht).2
  · change π ⟨1/4,by norm_num,by norm_num⟩=L x
    rw [show π=(α'.trans β).trans γ from rfl,Path.trans_apply,dif_pos (by norm_num),Path.trans_apply,dif_pos (by norm_num)]
    have he:(⟨2*(2*(1/4:ℝ)),by norm_num,by norm_num⟩:I)=1:=Subtype.ext (by norm_num)
    rw [he,α'.target]
  · intro t
    let v:I:=⟨((t:ℝ)+1)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩
    change π v=L (ρ t)
    have hv:(v:ℝ)≤1/2:=by dsimp [v];linarith [t.2.2]
    rw [show π=(α'.trans β).trans γ from rfl,Path.trans_apply,dif_pos hv,Path.trans_apply]
    by_cases ht:t=0
    · subst t
      rw [dif_pos (by dsimp [v];norm_num)]
      have he:(⟨2*(2*(v:ℝ)),by dsimp [v];norm_num,by dsimp [v];norm_num⟩:I)=1:=Subtype.ext (by dsimp [v];norm_num)
      rw [he,α'.target,ρ.source]
    · have htp:0<(t:ℝ):=lt_of_le_of_ne t.2.1 (fun he=>ht (Subtype.ext he.symm))
      have hnot:¬2*(v:ℝ)≤1/2:=by dsimp [v];linarith
      rw [dif_neg hnot]
      have he:(⟨2*(2*(v:ℝ))-1,by dsimp [v];linarith [t.2.1],by dsimp [v];linarith [t.2.2]⟩:I)=t:=Subtype.ext (by dsimp [v];ring)
      rw [he]
      rfl

end GeneralMultibrot.ActualDLRealAttachment
