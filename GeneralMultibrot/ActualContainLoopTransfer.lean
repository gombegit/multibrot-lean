/- Genuine center-to-parameter marked peripheral loop transfer. Reversing the physical initial Jordan loop costs nothing; chronological actual disk motions preserve winding and the complete free class, and true geometric containment allows hyperbolic length monotonicity in the terminal punctured domain. -/
module
public import GeneralMultibrot.ActualContainSides
public import GeneralMultibrot.UnboundedPLYMarkedNet
public import GeneralMultibrot.UnboundedShortenClosedLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.Slod
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYMarkedNet
set_option maxHeartbeats 4000000

lemma reverse_enclosing {P E:Set ℂ}{J:ℝ→ℂ}(h:Enclosing P E J):Enclosing P E (fun t=>J (1-t)):=by
  have hm:MapsTo (fun t:ℝ=>1-t) (Icc 0 1) (Icc 0 1):=fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hOff:∀ z∈P∪E,∀ t∈Icc (0:ℝ) 1,J t≠z:=fun z hz t ht he=>h.avoid t ht (he.symm ▸ hz)
  refine ⟨h.cont.comp (by fun_prop) hm,by simpa using h.closed.symm,?_,fun t ht=>h.avoid _ (hm ht),?_,?_⟩
  · intro a ha b hb he
    rcases eq_or_lt_of_le ha.1 with ha0|ha0 <;> rcases eq_or_lt_of_le hb.1 with hb0|hb0
    · linarith
    · have e:J 0=J (1-b):=by simpa [←ha0,←h.closed] using he
      have q:=h.inj (by norm_num: (0:ℝ)∈Ico 0 1) ⟨by linarith [hb.2],by linarith⟩ e
      linarith [hb.2]
    · have e:J (1-a)=J 0:=by simpa [←hb0,←h.closed] using he
      have q:=h.inj ⟨by linarith [ha.2],by linarith⟩ (by norm_num:(0:ℝ)∈Ico 0 1) e
      linarith [ha.2]
    · have q:=h.inj ⟨by linarith [ha.2],by linarith⟩ ⟨by linarith [hb.2],by linarith⟩ he
      linarith
  · intro z hz
    change wind (fun t=>J (1-t)) z=1∨wind (fun t=>J (1-t)) z= -1
    rw [reverse_wind h.cont (hOff z (Or.inl hz))]
    rcases h.inside z hz with h'|h' <;> simp [h']
  · intro z hz
    change wind (fun t=>J (1-t)) z=0
    rw [reverse_wind h.cont (hOff z (Or.inr hz)),h.outside z hz,neg_zero]

lemma positive_orientation {P E:Set ℂ}(hPc:IsConnected P){J:ℝ→ℂ}(h:Enclosing P E J)(hS:PwSmooth J):
    ∃γ:ℝ→ℂ,Enclosing P E γ∧PwSmooth γ∧(∀z∈P,wind γ z=1)∧len (P∪E)ᶜ γ=len (P∪E)ᶜ J:=by
  obtain ⟨a,ha⟩:=hPc.nonempty
  have hconst:∀z∈P,wind J z=wind J a:=fun z hz=>wind_const h.cont h.closed hPc.isPreconnected
    (fun z hz t ht he=>h.avoid t ht (Or.inl (he.symm ▸ hz))) hz ha
  rcases h.inside a ha with hpos|hneg
  · exact ⟨J,h,hS,fun z hz=>(hconst z hz).trans hpos,rfl⟩
  · refine ⟨fun t=>J (1-t),reverse_enclosing h,reverse_smooth hS,?_,reverse_len _ _⟩
    intro z hz
    rw [reverse_wind h.cont (fun t ht he=>h.avoid t ht (Or.inl (he.symm ▸ hz))),hconst z hz,hneg,neg_neg]

/-- The whole true terminal compact set is already geometrically
contained in the carried cap. This is precisely the physical condition
exported by ActualContain.containment and actual_motion_chain_side.
The output is a true marked loop in the *actual* terminal domain. -/
theorem actual_short_loop_transfer {P K E:Set ℂ}(hP:IsCompact P)(hPc:IsConnected P)
    (hPf:IsPreconnected Pᶜ)(hPn:P.Nontrivial)(hE:E.Finite)
    (M:ℕ→Motion)(s:ℕ→ℂ)(hs:∀n,‖s n‖≤1/2)(N:ℕ)
    {φ Θ:ℂ→ℂ}(X:Ext K φ Θ)(hK:K.Nonempty)
    (hKsub:K⊆totalMotion M s N '' P)
    {J:ℝ→ℂ}(hJ:Enclosing P E J)(hSmooth:PwSmooth J)
    {L:ℝ}(hL:0≤L)(hLen:len (P∪E)ᶜ J≤ENNReal.ofReal L):
    ∃β:ℝ→ℂ,PwSmooth β∧MarkedLoop (K∪totalMotion M s N '' E)ᶜ φ β∧
      len (K∪totalMotion M s N '' E)ᶜ β≤ENNReal.ofReal (loopFactor^N*(1+L)-1):=by
  let H:=totalMotion M s N
  let Y:=(P∪E)ᶜ
  let Z:=(K∪H '' E)ᶜ
  have hYo:IsOpen Y:=(hP.isClosed.union hE.isClosed).isOpen_compl
  have hYc:IsConnected Y:=by
    have hEq:Y=Pᶜ\E:=by ext z;simp [Y]
    rw [hEq]
    have hpre:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
      (by simp [Complex.rank_real_complex]) hP.isClosed.isOpen_compl hPf hE.isClosed hE.isDiscrete
    exact ⟨⟨J 0, hEq ▸ hJ.avoid 0 (by simp)⟩,hpre⟩
  have hYn:Yᶜ.Nontrivial:=hPn.mono (by dsimp [Y];simp)
  obtain ⟨γ,hγ,hγS,hγW,hγLen⟩:=positive_orientation hPc hJ hSmooth
  obtain ⟨β,hβ,hβ0,hβm,hβH,hβLen⟩:=actual_motion_chain_short_loop M s hs hYo hYc hYn hγS hγ.closed hγ.avoid hL
    (by rw [hγLen];exact hLen) N
  have hSub:H '' Y⊆Z:=by
    rw [show H '' Y=(H '' P∪H '' E)ᶜ by dsimp [Y];rw [←image_union,←image_compl_eq H.bijective]]
    exact compl_subset_compl.2 (union_subset_union_left _ hKsub)
  have hEncl:Enclosing K (H '' E) (fun t=>H (γ t)):=by
    refine ⟨H.continuous.comp_continuousOn hγ.cont,congrArg H hγ.closed,H.injective.comp_injOn hγ.inj,
      fun t ht=>hSub ⟨γ t,hγ.avoid t ht,rfl⟩,?_,?_⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩:=hKsub hx
      left
      rw [actual_motion_chain_wind M s hs hγ.cont hγ.closed
        (fun t ht he=>hγ.avoid t ht (Or.inl (he.symm ▸ hz))) N]
      exact hγW z hz
    · rintro _ ⟨z,hz,rfl⟩
      rw [actual_motion_chain_wind M s hs hγ.cont hγ.closed
        (fun t ht he=>hγ.avoid t ht (Or.inr (he.symm ▸ hz))) N]
      exact hγ.outside z hz
  obtain ⟨a,ha⟩:=hK
  have hpos:wind (fun t=>H (γ t)) a=1:=by
    obtain ⟨z,hz,rfl⟩:=hKsub ha
    rw [actual_motion_chain_wind M s hs hγ.cont hγ.closed
      (fun t ht he=>hγ.avoid t ht (Or.inl (he.symm ▸ hz))) N]
    exact hγW z hz
  obtain ⟨r,hr,hmark⟩:=positive_enclosing_marked X hEncl ha hpos
  refine ⟨β,hβ,⟨r,hr,fun u hu=>free_trans (hmark u hu) (free_mono hβH hSub)⟩,?_⟩
  exact (len_mono_domain (H.isOpenMap _ hYo) hSub hβm).trans hβLen

/-- Exact source geometric route: a genuine marked terminal curve,
with the actual image of an interior point in the true filled set,
forces containment of the entire filled set in the carried compact cap. -/
theorem actual_cap_transport_contains {U K D D':Set ℂ}(hUo:IsOpen U)(hUb:Bornology.IsBounded U)
    (hUc:IsConnected U){J:ℝ→ℂ}(hJ:ContinuousOn J (Icc 0 1))(h01:J 0=J 1)
    (hi:InjOn J (Ico 0 1))(hFr:J '' Icc 0 1=frontier U)
    (M:ℕ→Motion)(s:ℕ→ℂ)(hs:∀n,‖s n‖≤1/2)(N:ℕ)
    {d l:ℕ}{F:ℂ→ℂ}(V:Dyn d F K D D'){φ Θ:ℂ→ℂ}(X:Ext K φ Θ)
    {α:ℂ}{R:Bool→ℝ→ℂ}{T:Set ℝ}
    (C:Marked F K α R l (fun t=>totalMotion M s N (J t)) T)
    {z:ℂ}(hz:z∈U)(hzK:totalMotion M s N z∈K):K⊆totalMotion M s N '' closure U:=by
  have hJordan:TauCeti.IsJordanDomain U:=⟨hUo,hUc,hUb,hFr ▸ TauCeti.isJordanCurve_image_Icc one_pos hJ h01 hi⟩
  obtain ⟨hP,hPc,hPf,hPn⟩:=GeneralMultibrot.ActualJordanRingHeight.jordan_closure_full_nontrivial hJordan
  obtain ⟨havoid,hwind⟩:=actual_cap_wind_nonzero hUo hUb hJ h01 hi hFr hz
  have hK:=containment C V X hzK (fun t ht he=>havoid t ht ((totalMotion M s N).injective he))
    (by rwa [actual_motion_chain_wind M s hs hJ h01 havoid N])
  rw [actual_motion_chain_side M s hs N hJ h01] at hK
  exact hK.trans (image_mono (side_subset_full hP hPf hJ h01 (by rw [hFr];exact frontier_subset_closure)))

end GeneralMultibrot.ActualContain
