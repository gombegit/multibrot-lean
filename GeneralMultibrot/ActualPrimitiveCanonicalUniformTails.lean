/-
SPDX-License-Identifier: Apache-2.0
The same physical finite canonical measured rectangles can be chosen
with joint boundary limits, not merely separate vertical pointwise
limits. The trimmed transverse closed interval [1,W-1] lies strictly
inside the genuine horizontal side, so compactness gives UNIFORM
small terminal bands, without throwing away any transverse mass.
Source-only under guard; original measured family unchanged.
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
namespace GeneralMultibrot.ActualPrimitiveCanonicalUniformTails
set_option maxHeartbeats 5500000
variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
theorem exists_measured_canonical_family_joint (H : Sys Y N P h) {m : ℕ}
    (a : Fin m → Arc P h) (hneq : ∀ i j, i ≠ j → ¬ (a i).Rel H.pos (a j)) :
    ∃ D:MeasuredCanonicalFamily H a,∀i,JointEnds (h (a i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ := by
  classical
  have hRec(i:Fin m):∃R:Rec (a i),JointEnds (h (a i).e) R.lo R.hi R.W R.Φ:=by
    obtain ⟨lo,hi,h1,h2⟩:=H.Jv_Ioo (a i).L (a i).N
    obtain ⟨W,Φ,Ψ,hQ,hJ⟩:=quadMapJoint (h (a i).e) lo hi (H.pos _) h1
    exact ⟨⟨lo,hi,W,Φ,Ψ,h1,h2,hQ⟩,hJ⟩
  choose R hJoint using hRec
  let X : Fin m → ℝ := fun i => max 0 ((R i).W - 2)
  let q : Fin m → ℂ → ℂ := fun i z => P (a i).e ((R i).Φ (z+1))
  have hbox (i : Fin m) (z : ℂ) (hz : z ∈ Bx (X i)) :
      (z+1 : ℂ) ∈ Bx (R i).W ∧ (z+1).re ∈ Ioo 1 ((R i).W-1) := by
    have hp : 0 < (R i).W - 2 := by
      by_contra hp
      have h0 : X i = 0 := max_eq_left (not_lt.mp hp)
      exact (not_lt.mpr hz.1.1.le) (h0 ▸ hz.1.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    have hz₀ := hz.1.1
    have hz₁ := hz.1.2
    rw [he] at hz₁
    refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
    · simp; linarith
    · simp; linarith
    · simpa using hz.2
    · simp; linarith
    · simp; linarith
  have rect : Rects Y X q := by
    refine ⟨fun i => le_max_left _ _,?_,?_,?_,?_⟩
    · intro i
      exact (H.af (a i).e).diff.comp ((R i).q.d.comp (by fun_prop)
        (fun z hz => (hbox i z hz).1)) (fun z hz => (R i).q.m (hbox i z hz).1)
    · intro i z hz z' hz' e
      have he := meet_self H (R i) (hbox i z hz).1 (hbox i z' hz').1
        (hbox i z hz).2 (hbox i z' hz').2 e
      exact add_right_cancel he
    · intro i z hz
      exact (H.af (a i).e).maps ((R i).q.m (hbox i z hz).1)
    · intro i j hij
      refine disjoint_left.mpr ?_
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
      exact hneq i j hij (meet_rel H (R i) (R j) (hbox i z hz).1 (hbox j w hw).1
        (hbox i z hz).2 (hbox j w hw).2 he.symm)
  have hwin (i : Fin m) (x : ℝ) (hx : x ∈ Ioo 0 (X i)) :
      x+1 ∈ Ioo 0 (R i).W := by
    have hp : 0 < (R i).W-2 := by
      by_contra hn
      have h0 : X i = 0 := max_eq_left (not_lt.mp hn)
      exact (not_lt.mpr hx.1.le) (h0 ▸ hx.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have eqLeaf (i : Fin m) (x y : ℝ) :
      q i (x+y*I) = P (a i).e ((R i).Φ ((x+1:ℝ)+y*I)) := by
    change P (a i).e ((R i).Φ ((x:ℂ)+y*I+1)) = _
    congr 2
    push_cast
    ring
  refine ⟨⟨R,X,q,fun _ => rfl,fun _ _ => rfl,rect,?_,?_⟩,hJoint⟩
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).e).low O hO
    obtain ⟨v,hv⟩ := (R i).q.start (x+1) (hwin i x hx)
    have hv' : Tendsto (fun y : ℝ => ((R i).Φ ((x+1:ℝ)+y*I)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (v:ℂ)).comp hv
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).1,hv'.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf]
    exact hlow _ ((R i).q.m hy) hlow'
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).f).low O hO
    obtain ⟨v,hv,hlim⟩ := (R i).q.fin (x+1) (hwin i x hx)
    have hvJ : v ∈ (a i).J := by rw [(R i).J_eq]; exact hv
    obtain ⟨α,β,γ,δ,C⟩ := H.cf (a i).L (a i).N
    obtain ⟨u,hu⟩ := C.lim_up (a i).L.m hvJ
    have hS : Tendsto (fun y : ℝ => (R i).Φ ((x+1:ℝ)+y*I)) (𝓝[<] (1:ℝ))
        (𝓝[S (h (a i).e)] ((v:ℂ)+h (a i).e*I)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,((pt_ev (hwin i x hx)).2).mono fun y hy => (R i).q.m hy⟩
    have ht : Tendsto (fun y : ℝ => ((a i).T ((R i).Φ ((x+1:ℝ)+y*I))).im)
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (u:ℂ)).comp (hu.comp hS)
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).2,ht.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf,← (a i).L.c _ ((R i).q.m hy)]
    exact hlow _ ((a i).L.m ((R i).q.m hy)) hlow'


/-- Compact set of horizontal boundary points, with genuine
within-rectangle eventual membership, has a uniform good
thickening relative to that same rectangle. -/
theorem actual_uniform_near_compact {K S A:Set ℂ}(hK:IsCompact K)
    (hf:∀z∈K,A∈𝓝[S] z):
    ∃δ>0,thickening δ K∩S⊆A:=by
  let B:=Sᶜ∪A
  have hInt:K⊆interior B:=by
    intro z hz
    rw[mem_interior_iff_mem_nhds]
    obtain ⟨U,hU,hSub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hf z hz)
    apply mem_of_superset hU
    intro x hx
    by_cases he:x∈S
    · exact Or.inr (hSub ⟨hx,he⟩)
    · exact Or.inl he
  obtain ⟨δ,hδ,hδB⟩:=hK.exists_thickening_subset_open isOpen_interior hInt
  exact ⟨δ,hδ,fun z hz=>(show z∈B from interior_subset (hδB hz.1)).resolve_left (fun h=>h hz.2)⟩

variable {m:ℕ}{a:Fin m→Arc P h}(H:Sys Y N P h)(D:MeasuredCanonicalFamily H a)
variable (hJoint:∀i,JointEnds (h (a i).e) (D.R i).lo (D.R i).hi (D.R i).W (D.R i).Φ)
variable (i:Fin m)(hPos:0<D.X i)
include hPos in
theorem width_positive_eq:D.X i=(D.R i).W-2:=by
  rw[D.width_eq];rw[D.width_eq] at hPos
  exact max_eq_right (by by_contra! hn;rw[max_eq_left hn.le] at hPos;exact (lt_irrefl _ hPos))
include hPos in
theorem actual_trimmed_real_inside(x:ℝ)(hx:x∈Icc (0:ℝ) (D.X i)):
    x+1∈Ioo (0:ℝ) (D.R i).W:=by
  rw[width_positive_eq H D i hPos] at hx
  exact ⟨by linarith[hx.1],by linarith[hx.2]⟩
include hJoint hPos in
theorem actual_uniform_start (O:Set ℂ)(hO:O∈N (a i).e):
    ∃δ>0,δ<1/2∧∀x∈Icc (0:ℝ) (D.X i),∀y∈Ioo (0:ℝ) δ,D.q i ((x:ℂ)+y*I)∈O:=by
  let R:=D.R i
  let K:Set ℂ:=(fun x:ℝ=>(x:ℂ)+1) ''Icc 0 (D.X i)
  let A:Set ℂ:=(fun w=>P (a i).e (R.Φ w)) ⁻¹'O
  have hK:IsCompact K:=isCompact_Icc.image (by fun_prop)
  have hf:∀w∈K,A∈𝓝[Bx R.W] w:=by
    rintro w ⟨x,hx,rfl⟩
    have hx':x+1∈Ioo (0:ℝ) R.W:=actual_trimmed_real_inside H D i hPos x hx
    obtain ⟨v,hv⟩:=(hJoint i).1 (x+1) hx'
    obtain ⟨ε,hε,hLow⟩:=(H.af (a i).e).low O hO
    have hvR:Tendsto R.Φ (𝓝[Bx R.W] ((x:ℂ)+1)) (𝓝 (v:ℂ)):=by
      simpa [R, ofReal_add, ofReal_one] using hv
    have hI:Tendsto (fun w=>(R.Φ w).im) (𝓝[Bx R.W] ((x:ℂ)+1)) (𝓝 0):=by
      simpa only [Function.comp_def, ofReal_im] using (continuous_im.tendsto (v:ℂ)).comp hvR
    filter_upwards[self_mem_nhdsWithin,hI.eventually_lt_const hε] with w hw hI'
    change P (a i).e (R.Φ w) ∈ O
    exact hLow _ (R.q.m hw) hI'
  obtain ⟨δ,hδ,hA⟩:=actual_uniform_near_compact hK hf
  let ε:=min δ (1/4)
  refine ⟨ε,lt_min hδ (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro x hx y hy
  let w:ℂ:=(x:ℂ)+y*I+1
  have hw: w∈Bx R.W:=by
    have hx':x+1∈Ioo (0:ℝ) R.W:=actual_trimmed_real_inside H D i hPos x hx
    have hy':y∈Ioo (0:ℝ) 1:=⟨hy.1,hy.2.trans (by dsimp[ε];linarith[min_le_right δ (1/4:ℝ)])⟩
    have he:w=((x+1:ℝ):ℂ)+y*I:=by dsimp [w]; push_cast; ring
    rw [he]
    exact CanonicalQuadCore.bx_pt hx' hy' 
  have hN:w∈thickening δ K:=mem_thickening_iff.2 ⟨(x:ℂ)+1,⟨x,hx,rfl⟩,by
    change dist ((x:ℂ)+y*I+1) ((x:ℂ)+1)<δ
    rw[dist_eq_norm,show (x:ℂ)+y*I+1-((x:ℂ)+1)=y*I by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1,norm_I,mul_one]
    exact hy.2.trans_le (min_le_left _ _)⟩
  rw[D.chart_eq]
  exact hA ⟨hN,hw⟩
include hJoint hPos in
theorem actual_uniform_finish (O:Set ℂ)(hO:O∈N (a i).f):
    ∃δ>0,δ<1/2∧∀x∈Icc (0:ℝ) (D.X i),∀y∈Ioo (1-δ) (1:ℝ),D.q i ((x:ℂ)+y*I)∈O:=by
  let R:=D.R i
  let K:Set ℂ:=(fun x:ℝ=>(x:ℂ)+1+I) ''Icc 0 (D.X i)
  let A:Set ℂ:=(fun w=>P (a i).e (R.Φ w)) ⁻¹'O
  have hK:IsCompact K:=isCompact_Icc.image (by fun_prop)
  have hf:∀w∈K,A∈𝓝[Bx R.W] w:=by
    rintro w ⟨x,hx,rfl⟩
    have hx':x+1∈Ioo (0:ℝ) R.W:=actual_trimmed_real_inside H D i hPos x hx
    obtain ⟨v,hv,hlim⟩:=(hJoint i).2 (x+1) hx'
    have hvJ:v∈(a i).J:=R.J_eq.symm ▸ hv
    obtain ⟨α,β,γ,δ,C⟩:=H.cf (a i).L (a i).N
    obtain ⟨u,hu⟩:=C.lim_up (a i).L.m hvJ
    have hS:Tendsto R.Φ (𝓝[Bx R.W] ((x:ℂ)+1+I)) (𝓝[S (h (a i).e)] ((v:ℂ)+h (a i).e*I)):=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [R, ofReal_add, ofReal_one] using hlim,
        Filter.mem_of_superset
          (self_mem_nhdsWithin (a:=((x:ℂ)+1+I)) (s:=Bx R.W)) (fun z hz=>R.q.m hz)⟩
    have hI:Tendsto (fun w=>((a i).T (R.Φ w)).im) (𝓝[Bx R.W] ((x:ℂ)+1+I)) (𝓝 0):=by
      simpa [Function.comp_def] using (continuous_im.tendsto (u:ℂ)).comp (hu.comp hS)
    obtain ⟨ε,hε,hLow⟩:=(H.af (a i).f).low O hO
    filter_upwards[self_mem_nhdsWithin,hI.eventually_lt_const hε] with w hw hI'
    change P (a i).e (R.Φ w) ∈ O
    rw[show P (a i).e (R.Φ w)=P (a i).f ((a i).T (R.Φ w)) from ((a i).L.c _ (R.q.m hw)).symm]
    exact hLow _ ((a i).L.m (R.q.m hw)) hI'
  obtain ⟨δ,hδ,hA⟩:=actual_uniform_near_compact hK hf
  let ε:=min δ (1/4)
  refine ⟨ε,lt_min hδ (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro x hx y hy
  let w:ℂ:=(x:ℂ)+y*I+1
  have hw: w∈Bx R.W:=by
    have hx':x+1∈Ioo (0:ℝ) R.W:=actual_trimmed_real_inside H D i hPos x hx
    have hεlt:ε<1:=(min_le_right δ (1/4:ℝ)).trans_lt (by norm_num)
    have hy':y∈Ioo (0:ℝ) 1:=⟨(sub_pos.mpr hεlt).trans hy.1,hy.2⟩
    have he:w=((x+1:ℝ):ℂ)+y*I:=by dsimp [w]; push_cast; ring
    rw [he]
    exact CanonicalQuadCore.bx_pt hx' hy' 
  have hN:w∈thickening δ K:=mem_thickening_iff.2 ⟨(x:ℂ)+1+I,⟨x,hx,rfl⟩,by
    change dist ((x:ℂ)+y*I+1) ((x:ℂ)+1+I)<δ
    rw[dist_eq_norm,show (x:ℂ)+y*I+1-((x:ℂ)+1+I)=((y-1:ℝ):ℂ)*I by push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.2 hy.2),norm_I,mul_one]
    linarith[hy.1,min_le_left δ (1/4:ℝ)]⟩
  rw[D.chart_eq]
  exact hA ⟨hN,hw⟩
end GeneralMultibrot.ActualPrimitiveCanonicalUniformTails
