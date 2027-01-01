/- Source-only. Lift the actual ordered rank bridge into the SAME
child disk via a cross map whose partial ray lands at its fixed
base 0. Then compose the B10 metric tau, the exact corrected
child oldLift, and the omega class. The new reference is the
old reference followed by the actual rank bridge, rather than an
unjustified fresh high ray with the same physical endpoint. -/
module
public import GeneralMultibrot.ActualB13NativeOuterReferenceArm
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
public import GeneralMultibrot.ActualB13LandedPrefixCmp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 5000000

/-- Full child lift of the actual complete raw prefix followed by
the partial channel. The partial endpoint was outside the parent
universal disk, but the pin-selected G makes its target limit
the literal child base. The physical endpoint is checked against
the actual child projection at zero. -/
theorem actual_rank_bridge_child_disk_lift
    {Φ Ψ G:ℂ→ℂ}(hGc:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hP:∀z∈𝔻,Ψ (G z)=Φ z)
    {v x:ℂ}{g ζ β:ℝ→ℂ}
    (hg:FullPath 𝔻 0 v g)
    (hζm:MapsTo ζ I₀ 𝔻)(hζc:ContinuousOn ζ (Ioo 0 1))
    (hζ0:ζ 0=v)(hζL:Tendsto ζ (𝓝[>]0) (𝓝 v))
    (hG1:Tendsto (G∘ζ) (𝓝[<]1) (𝓝 0))
    (hβ:∀t∈I₀,β t=join (Φ∘g) (Φ∘ζ) t)
    (hβ1:β 1=x)(hΨ0:Ψ 0=x):
    ∃r:ℝ→ℂ,FullPath 𝔻 (G 0) 0 r∧EqOn (Ψ∘r) β I₁:=by
  let η:=TauCeti.extendIoo (0:ℝ) 1 (G v) 0 (G∘ζ)
  have hη0:η 0=G v:=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hη1:η 1=0:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hηI:∀t∈Ioo (0:ℝ) 1,η t=G (ζ t):=fun t ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hv:v∈𝔻:=hg.2.2.2 ▸ hg.2.1 oI
  have hGL:Tendsto (G∘ζ) (𝓝[>]0) (𝓝 (G v)):=
    (hGc.continuousAt (isOpen_ball.mem_nhds hv)).tendsto.comp hζL
  have hηc:ContinuousOn η I₁:=TauCeti.continuousOn_Icc_extendIoo
    (hGc.comp hζc (hζm.mono_left Ioo_subset_Ico_self)) hGL hG1
  have hηm:MapsTo η I₁ 𝔻:=by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · rw[←e,hη0];exact hGm hv
    rcases ht.2.eq_or_lt with e'|e'
    · rw[e',hη1];exact mem_ball_self one_pos
    · rw[hηI _ ⟨e,e'⟩];exact hGm (hζm ⟨e.le,e'⟩)
  have hη:FullPath 𝔻 (G v) 0 η:=⟨hηc,hηm,hη0,hη1⟩
  let r:=join (G∘g) η
  have hr:FullPath 𝔻 (G 0) 0 r:=(hg.compOn hGc hGm).cat hη
  refine ⟨r,hr,?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · rw[e,Function.comp_apply,hr.2.2.2,hΨ0,hβ1]
  · rw[hβ _ ⟨ht.1,e⟩]
    change Ψ (join (G∘g) η t)=join (Φ∘g) (Φ∘ζ) t
    by_cases h:t≤1/2
    · simp only[ActualB13LandedPathClass.join,if_pos h,Function.comp_apply]
      exact hP _ (hg.2.1 ⟨by linarith[ht.1],by linarith⟩)
    · simp only[ActualB13LandedPathClass.join,if_neg h,Function.comp_apply]
      have hq:2*t-1∈Ioo (0:ℝ) 1:=⟨by linarith[not_le.1 h],by linarith⟩
      rw[hηI _ hq]
      exact hP _ (hζm (Ioo_subset_Ico_self hq))

/-- Exact adjacent class recursion. The tau ends at b in the
parent; the next metric tail starts at the *actual corrected*
child lift G b. The old high/rank reference is retained by
hOld, not chosen after comparison. -/
theorem actual_native_omega_rank_step
    {O:Set ℂ}{Φ Ψ G:ℂ→ℂ}
    (hΦc:ContinuousOn Φ 𝔻)(hΦm:MapsTo Φ 𝔻 O)
    (hΨc:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hGc:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hP:∀z∈𝔻,Ψ (G z)=Φ z)
    {p a b:ℂ}{ω ω' H β τ r₀ r₁ rβ:ℝ→ℂ}
    (W:FullPath O p (Φ a) ω)
    (T:FullPath 𝔻 a b τ)
    (R₀:FullPath 𝔻 a 0 r₀)
    (R₁:FullPath 𝔻 (G b) 0 r₁)
    (Rβ:FullPath 𝔻 (G 0) 0 rβ)
    (hβ:EqOn (Ψ∘rβ) β I₁)
    (hOld:Lnd O (join ω (Φ∘r₀)) H)
    (hStep:Lnd O ω' (join ω (Φ∘τ))):
    Lnd O (join ω' (Ψ∘r₁)) (join H β):=by
  have hA:a∈𝔻:=R₀.2.2.1 ▸ R₀.2.1 zI
  have hB:b∈𝔻:=T.2.2.2 ▸ T.2.1 oI
  have h0:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  have hτ:=T.compOn hΦc hΦm
  have hr₀:=R₀.compOn hΦc hΦm
  have hr₁:=R₁.compOn hΨc hΨm
  have hrβ:=Rβ.compOn hΨc hΨm
  have hτ₁:FullPath O (Φ a) (Φ b) (Φ∘τ):=hτ
  have hRef:=actual_same_disk_cap_reselection hΨc hΨm
    ((T.compOn hGc hGm).cat R₁) ((R₀.compOn hGc hGm).cat Rβ)
  have hRel:Lnd O (join (Φ∘τ) (Ψ∘r₁)) (join (Φ∘r₀) β):=by
    rw[comp_join_eq,comp_join_eq] at hRef
    refine hRef.congr ?_ ?_
    · intro t ht
      by_cases e:t≤1/2
      · simp only[ActualB13LandedPathClass.join,if_pos e,Function.comp_apply]
        exact hP _ (T.2.1 ⟨by linarith[ht.1],by linarith⟩)
      · simp only[ActualB13LandedPathClass.join,if_neg e]
    · intro t ht
      by_cases e:t≤1/2
      · simp only[ActualB13LandedPathClass.join,if_pos e,Function.comp_apply]
        exact hP _ (R₀.2.1 ⟨by linarith[ht.1],by linarith⟩)
      · simp only[ActualB13LandedPathClass.join,if_neg e]
        exact hβ ⟨by linarith[not_le.1 e],by linarith[ht.2]⟩
  have hr₁B:FullPath O (Φ b) (Ψ 0) (Ψ∘r₁):=by simpa only[hP _ hB] using hr₁
  have hβPath:FullPath O (Φ 0) (Ψ 0) β:=by
    refine ⟨hrβ.1.congr hβ.symm,?_,?_,?_⟩
    · intro t ht;rw[←hβ ht];exact hrβ.2.1 ht
    · rw[←hβ zI,hrβ.2.2.1,hP _ h0]
    · rw[←hβ oI,hrβ.2.2.2]
  have hStart:ω' 1=(Ψ∘r₁) 0:=by
    rw[hStep.ends.2,join_one,hτ.2.2.2,hr₁B.2.2.1]
  have hJoin:=hStep.cat hr₁B.refl_class hStart
  have hAssoc:=actual_landed_concat_assoc W hτ hr₁B.asLanded
  have hJoinRel:=W.refl_class.cat hRel (by rw[join_zero,W.2.2.2,hτ.2.2.1])
  have hAssoc':=actual_landed_concat_assoc W hr₀ hβPath.asLanded
  have hEnd:join ω (Φ∘r₀) 1=β 0:=by rw[join_one,hr₀.2.2.2,hβPath.2.2.1]
  exact hJoin.trans (hAssoc.trans (hJoinRel.trans (hAssoc'.symm.trans (hOld.cat hβPath.refl_class hEnd))))

end GeneralMultibrot.ActualNormalizedFilledEnd
