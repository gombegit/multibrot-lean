/-
Private general-degree Multibrot. Exact S5 length/area and physical
overflow width in one genuine normalized Δ_x disk. This is the disk
counterpart of the verified universal-half-plane marked rectangles;
the crossing input is the actual ideal circle cyclic order.
-/
module
public import GeneralMultibrot.ActualStarDiskCrossing
public import GeneralMultibrot.CanonicalMarkedOverflowWidth

@[expose] public section
open Set Filter Topology Complex Metric Function unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualStarDiskCrossing
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualDiskMarkedWidth
set_option maxHeartbeats 2000000

def disk:Set ℂ:=ball 0 1

/-- Conformal rectangle of true marked disk sides including complete
inverse approach limits from the open disk. -/
structure FullMarkedDiskRectangle (W:ℝ) (A B:Set ℂ) (F G:ℂ→ℂ) : Prop where
  pos:0<W
  d:DifferentiableOn ℂ F (Bx W)
  d':DifferentiableOn ℂ G disk
  m:MapsTo F (Bx W) disk
  m':MapsTo G disk (Bx W)
  l:∀z∈Bx W,G (F z)=z
  r:∀z∈disk,F (G z)=z
  start:∀s∈Ioo 0 W,∃a∈A,Tendsto (fun y:ℝ=>F (s+y*Complex.I)) (𝓝[>] 0) (𝓝 a)
  fin:∀s∈Ioo 0 W,∃b∈B,Tendsto (fun y:ℝ=>F (s+y*Complex.I)) (𝓝[<] 1) (𝓝 b)
  bot:∀a∈A,Tendsto (fun z=>(G z).im) (𝓝[disk] a) (𝓝 0)
  top:∀b∈B,Tendsto (fun z=>(G z).im) (𝓝[disk] b) (𝓝 1)

/-- Actual proper vertical leaf in the normalized disk, with genuine
ordinary ideal endpoints and exact interior formula. -/
theorem FullMarkedDiskRectangle.leaf_path {W:ℝ}{A B:Set ℂ}{F G:ℂ→ℂ}
    (H:FullMarkedDiskRectangle W A B F G) {s:ℝ}{a b:ℂ}
    (hs:s∈Ioo 0 W) (ha:‖a‖=1) (hb:‖b‖=1) (hab:a≠b)
    (hLa:Tendsto (fun y:ℝ=>F (s+y*Complex.I)) (𝓝[>] 0) (𝓝 a))
    (hLb:Tendsto (fun y:ℝ=>F (s+y*Complex.I)) (𝓝[<] 1) (𝓝 b)) :
    ∃α:Path a b,Injective α∧
      (∀t∈Ioo (0:unitInterval) 1,α t=F (s+(t:ℝ)*Complex.I))∧
      ∀t∈Ioo (0:unitInterval) 1,α t∈disk := by
  let f:ℝ→ℂ:=fun t=>F (s+t*Complex.I)
  have hf:ContinuousOn f (Ioo 0 1):=H.d.continuousOn.comp (by fun_prop) (fun t ht=>bx_pt hs ht)
  let α:=Path.ofContinuousOnIoo zero_lt_one hf hLa hLb
  have hval:∀ t∈Ioo (0:unitInterval) 1,α t=f t:=by
    intro t ht
    rw [Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    congr 1
    simp [AffineMap.lineMap_apply_ring]
  have hmem (t:unitInterval) (ht:t∈Ioo (0:unitInterval) 1):α t∈disk:=by
    rw [hval t ht]
    exact H.m (bx_pt hs ht)
  have hInj:InjOn α (Ioo (0:unitInterval) 1):=by
    intro x hx y hy he
    rw [hval x hx,hval y hy] at he
    have he':G (F (s+(x:ℝ)*Complex.I))=G (F (s+(y:ℝ)*Complex.I)):=congrArg G he
    rw [H.l _ (bx_pt hs hx),H.l _ (bx_pt hs hy)] at he'
    exact Subtype.ext (by simpa using congrArg Complex.im he')
  have h0:α 0∉disk:=by
    rw [α.source]
    exact fun h=>not_lt_of_ge ha.ge (mem_ball_zero_iff.1 h)
  have h1:α 1∉disk:=by
    rw [α.target]
    exact fun h=>not_lt_of_ge hb.ge (mem_ball_zero_iff.1 h)
  refine ⟨α,?_,hval,hmem⟩
  intro x y he
  rcases TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo h0 h1 hmem hInj
      ⟨unitInterval.nonneg x,unitInterval.le_one x⟩ ⟨unitInterval.nonneg y,unitInterval.le_one y⟩ he with h|⟨hx,hy⟩|⟨hx,hy⟩
  · exact h
  · rw [hx,hy,α.source,α.target] at he
    exact (hab he).elim
  · rw [hx,hy,α.source,α.target] at he
    exact (hab he.symm).elim

/-- Both whole ideal pairs alternate. This exact all-point statement
is supplied directly by the actual physical star geometry. -/
def LinkedDiskSides (A B C D:Set ℂ):Prop:=
  ∀a∈A,∀b∈B,∀c∈C,∀d∈D,∃α β γ δ:ℝ,
    phaseAngle α=a∧phaseAngle β=c∧phaseAngle γ=b∧phaseAngle δ=d∧
    α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧
    ((β<γ∧γ<δ)∨(δ<γ∧γ<β))

/-- The exact S5 width product in the common disk follows from actual
strictly interior leaf crossing and the verified length-area theorem. -/
theorem linked_disk_rectangle_width {W V:ℝ}{A B C D:Set ℂ}
    {F G P Q:ℂ→ℂ} (H:FullMarkedDiskRectangle W A B F G)
    (K:FullMarkedDiskRectangle V C D P Q) (hOrder:LinkedDiskSides A B C D) :
    W*V≤1 := by
  let T:=Q∘F
  let R:=G∘P
  have L:BI W V T R:=⟨K.d'.comp H.d H.m,K.m'.comp H.m,H.d'.comp K.d K.m,H.m'.comp K.m,
    (fun z hz=>by dsimp [T,R];rw [K.r _ (H.m hz),H.l z hz]),
    (fun z hz=>by dsimp [T,R];rw [H.r _ (K.m hz),K.l z hz])⟩
  have hCross:∀s∈Ioo 0 W,∀t∈Ioo 0 V,
      ∃y∈Ioo (0:ℝ) 1,(T (s+y*Complex.I)).re=t:=by
    intro s hs t ht
    obtain ⟨a,ha,hLa⟩:=H.start s hs
    obtain ⟨b,hb,hLb⟩:=H.fin s hs
    obtain ⟨c,hc,hLc⟩:=K.start t ht
    obtain ⟨d,hd,hLd⟩:=K.fin t ht
    obtain ⟨α,β,γ,δ,haEq,hcEq,hbEq,hdEq,hαβ,hαγ,hαδ,hβ1,hγ1,hδ1,hO⟩:=hOrder a ha b hb c hc d hd
    subst a;subst b;subst c;subst d
    have hab:=GeneralMultibrot.ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn hαγ hγ1
    have hcd:phaseAngle β≠phaseAngle δ:=by
      rcases hO with ⟨h,h'⟩|⟨h,h'⟩
      · exact GeneralMultibrot.ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn (h.trans h') (by linarith)
      · exact (GeneralMultibrot.ActualCharacteristicGapWidth.phaseAngle_ne_of_strict_turn (h.trans h') (by linarith)).symm
    obtain ⟨γ₁,hγ₁,hγ₁F,hγ₁B⟩:=H.leaf_path hs (norm_phaseAngle _) (norm_phaseAngle _) hab hLa hLb
    obtain ⟨γ₂,hγ₂,hγ₂F,hγ₂B⟩:=K.leaf_path ht (norm_phaseAngle _) (norm_phaseAngle _) hcd hLc hLd
    obtain ⟨x,hx,y,hy,he⟩:=actual_disk_alternating_crosscut_intersection_either hαβ hαγ hαδ hβ1 hγ1 hδ1 hO γ₁ γ₂ hγ₁ hγ₁B hγ₂B
    rw [hγ₁F x hx,hγ₂F y hy] at he
    refine ⟨x,hx,?_⟩
    change (Q (F (s+(x:ℝ)*Complex.I))).re=t
    rw [he,K.l _ (bx_pt ht hy)]
    simp
  have he:=L.ab (a:=V) (b:=W) K.pos H.pos le_rfl hCross
  simpa [mul_comm] using he

/-- Genuine smooth physical curves coming from proper open-disk
paths with actual marked ideal endpoints, allowing immersion sheets. -/
def SmoothDiskMarkedSide (P:ℂ→ℂ) (Pd:DifferentiableOn ℂ P disk)
    (A B:Set ℂ) (γ:Curve PathI ℂ):Prop:=
  ∃(f:ℝ→ℂ) (fd:DifferentiableOn ℝ f PathI) (fm:MapsTo f PathI disk),
    γ=smoothCurve (P∘f) (Pd.continuousOn.comp fd.continuousOn fm) ∧
    (∃a∈A,Tendsto f (𝓝[>] 0) (𝓝 a)) ∧
    (∃b∈B,Tendsto f (𝓝[<] 1) (𝓝 b))

/-- Actual physical width bound via full inverse side limits and
holomorphic immersion overflow. No bound on projection multiplicity. -/
theorem physical_marked_disk_width {W:ℝ}{A B:Set ℂ}{F G P:ℂ→ℂ}
    (H:FullMarkedDiskRectangle W A B F G)
    (Pd:DifferentiableOn ℂ P disk) (Pne:∀z∈disk,deriv P z≠0)
    (Γ:Set (Curve PathI ℂ)) (hΓ:∀γ∈Γ,SmoothDiskMarkedSide P Pd A B γ) :
    width volume Γ≤ENNReal.ofReal W := by
  let U:=Bx W
  have hU:IsOpen U:=isOpen_Bx _
  have : PolishSpace U:=hU.polishSpace
  let Q:=P∘F
  have Qd:DifferentiableOn ℂ Q U:=Pd.comp H.d H.m
  have Fi:InjOn F U:=by
    intro z hz w hw e
    rw [←H.l z hz,←H.l w hw,e]
  have Qne:∀z∈U,deriv Q z≠0:=by
    intro z hz
    rw [show deriv Q z=deriv P (F z)*deriv F z from
      ((Pd.differentiableAt (isOpen_ball.mem_nhds (H.m hz))).hasDerivAt.comp z
        (H.d.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero (Pne _ (H.m hz)) (TauCeti.deriv_ne_zero_of_injOn H.d hU Fi hz)
  refine (actual_smooth_overflow_window hU hU.measurableSet Qd Qne Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hEq,⟨a,ha,hLa⟩,⟨b,hb,hLb⟩⟩:=hΓ γ hγ
    let g:=G∘f
    have gd:DifferentiableOn ℝ g PathI:=(H.d'.restrictScalars ℝ).comp fd fm
    have gm:MapsTo g PathI U:=H.m'.comp fm
    have hfg:EqOn (P∘f) (Q∘g) PathI:=fun t ht=>by
      change P (f t)=P (F (G (f t)))
      rw [H.r _ (fm ht)]
    have hbot:=(H.bot a ha).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hLa,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈PathI from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>fm ht)⟩)
    have htop:=(H.top b hb).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hLb,(show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈PathI from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>fm ht)⟩)
    refine ⟨g,gd,gm,hEq.trans (smoothCurve_eqOn hfg),?_⟩
    apply unit_of_coordinate gd hU.measurableSet imCLM abs_im_le_norm (a:=0)
    intro t ht
    have ht':t∈Ioo (0:ℝ) 1:=by simpa using ht
    obtain ⟨s,hs,hs'⟩:=(ev_lo hbot).1 t ht'.1
    obtain ⟨v,hv,hv'⟩:=(ev_hi htop).2 t ht'.2
    obtain ⟨u,hu,he⟩:=isPreconnected_Ioo.intermediate_value hs hv
      (continuous_im.comp_continuousOn gd.continuousOn) ⟨hs'.le,hv'.le⟩
    exact ⟨u,⟨hu,gm hu⟩,he⟩
  change volume (Bx W)=_
  rw [Bx,vol_Bx'];simp

/-- S5 exact physical product bound, including arbitrary sheet
projections of the two genuine linked proper path families. -/
theorem actual_linked_physical_disk_width {W V:ℝ}{A B C D:Set ℂ}
    {F G P Q p:ℂ→ℂ}
    (H:FullMarkedDiskRectangle W A B F G)
    (K:FullMarkedDiskRectangle V C D P Q)
    (Pd:DifferentiableOn ℂ p disk) (Pne:∀z∈disk,deriv p z≠0)
    (Γ Δ:Set (Curve PathI ℂ))
    (hΓ:∀γ∈Γ,SmoothDiskMarkedSide p Pd A B γ)
    (hΔ:∀γ∈Δ,SmoothDiskMarkedSide p Pd C D γ)
    (hOrder:LinkedDiskSides A B C D) :
    width volume Γ*width volume Δ≤1 := by
  have hW:=physical_marked_disk_width H Pd Pne Γ hΓ
  have hV:=physical_marked_disk_width K Pd Pne Δ hΔ
  have h:=linked_disk_rectangle_width H K hOrder
  refine (mul_le_mul' hW hV).trans ?_
  rw [←ENNReal.ofReal_mul H.pos.le,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

end GeneralMultibrot.ActualDiskMarkedWidth
