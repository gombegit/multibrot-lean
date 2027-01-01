/-  The geometric short-step alternative for the ACTUAL RoundPatch.
A common ambient Lipschitz bound and exact alignment on the
two prescribed nested circles give a uniform source buffer.
No Koebe estimate, lower derivative bound or global uniform
homeomorphism on the full piece is assumed here. -/
module
public import GeneralMultibrot.ActualB14PieceQcRoundPatch
public import GeneralMultibrot.ActualB14PieceQcUniformEndpointBound
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4500000

private theorem coord_closedBall_image (A:ℂ≃ₜℂ)(s:ℝ):
    {z:ℂ|‖A z‖≤s}=A.symm '' closedBall (0:ℂ) s:=by
  rw[←A.symm.preimage_symm];ext z;exact mem_closedBall_zero_iff.symm
private theorem coord_sphere_image (A:ℂ≃ₜℂ)(s:ℝ):
    {z:ℂ|‖A z‖=s}=A.symm '' sphere (0:ℂ) s:=by
  rw[←A.symm.preimage_symm];ext z;exact mem_sphere_zero_iff_norm.symm

/-- Two distinct fixed physical contour levels are separated by
a genuine positive Euclidean distance. -/
theorem actual_fixed_contour_level_separation (A:ℂ≃ₜℂ)
    {a b:ℝ}(ha:0≤a)(hb:0≤b)(hne:a≠b):
    ∃δ>0,∀x y:ℂ,‖A x‖=a→‖A y‖=b→δ≤dist x y:=by
  let X:={z:ℂ|‖A z‖=a}
  let Y:={z:ℂ|‖A z‖=b}
  have hX:IsCompact X:=by
    change IsCompact {z:ℂ|‖A z‖=a}
    rw[coord_sphere_image];exact (isCompact_sphere _ _).image A.symm.continuous
  have hY:IsCompact Y:=by
    change IsCompact {z:ℂ|‖A z‖=b}
    rw[coord_sphere_image];exact (isCompact_sphere _ _).image A.symm.continuous
  have hN:(X×ˢY).Nonempty:=by
    refine ⟨(A.symm (a:ℂ),A.symm (b:ℂ)),?_⟩
    change ‖A (A.symm (a:ℂ))‖=a∧‖A (A.symm (b:ℂ))‖=b
    simp[Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  obtain ⟨z,hz,hmin⟩:=(hX.prod hY).exists_isMinOn hN
    (show ContinuousOn (fun z:ℂ × ℂ=>dist z.1 z.2) (X×ˢY) from continuous_dist.continuousOn)
  have hx:‖A z.1‖=a:=hz.1
  have hy:‖A z.2‖=b:=hz.2
  have hpos:0<dist z.1 z.2:=dist_pos.2 (fun h=>hne (hx.symm.trans (by simpa [h] using hy)))
  exact ⟨_,hpos,fun x y hx hy=>hmin (show (x,y)∈X×ˢY from ⟨hx,hy⟩)⟩

/-- The actual strict annular coordinate is holomorphic wherever
the inverse coordinate is known to be holomorphic and injective. -/
theorem actual_pie_forward_holomorphic (A:ℂ≃ₜℂ){r:ℝ}
    (hA:DifferentiableOn ℂ A.symm (pieAnn r)):
    DifferentiableOn ℂ A {z:ℂ|1/r<‖A z‖∧‖A z‖<r}:=by
  have ho:IsOpen (pieAnn r):=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hi:InjOn A.symm (pieAnn r):=A.symm.injective.injOn
  have hh: A.symm '' pieAnn r = {z:ℂ|1/r<‖A z‖∧‖A z‖<r}:=by
    rw[←A.symm.preimage_symm];rfl
  have hd:=hA.invFunOn ho hi
  rw[hh] at hd
  exact hd.congr (fun z hz=>by
    have he:=hi.leftInvOn_invFunOn (show A z∈pieAnn r from hz)
    rw[A.symm_apply_apply] at he
    exact he.symm)

def roundCore {ι:Type*}{r:ℝ}(A:RoundAtlas ι r):Set ℂ:=
  {z|‖A.A z‖≤1∧∀i,1≤‖A.B i z‖}

theorem actual_round_core_compact {ι:Type*}[Fintype ι]{r:ℝ}(Q:RoundAtlas ι r)(hr:1<r):
    IsCompact (roundCore Q)∧roundCore Q⊆pieDomain Q.A Q.B r∧IsOpen (pieDomain Q.A Q.B r):=by
  have hEq:roundCore Q={z:ℂ|‖Q.A z‖≤1}∩⋂i,{z:ℂ|1≤‖Q.B i z‖}:=by ext z;simp[roundCore]
  have hK:IsCompact {z:ℂ|‖Q.A z‖≤1}:=by
    rw[coord_closedBall_image];exact (isCompact_closedBall _ _).image Q.A.symm.continuous
  have hrInv:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  have hO:pieDomain Q.A Q.B r={z:ℂ|‖Q.A z‖<r}∩⋂i,{z:ℂ|1/r<‖Q.B i z‖}:=by ext z;simp[pieDomain]
  refine ⟨?_,?_,?_⟩
  · rw[hEq];exact hK.inter_right (isClosed_iInter (fun i=>isClosed_le continuous_const (Q.B i).continuous.norm))
  · intro z hz;exact ⟨hz.1.trans_lt hr,fun i=>hrInv.trans_le (hz.2 i)⟩
  · rw[hO];exact (isOpen_lt Q.A.continuous.norm continuous_const).inter
      (isOpen_iInter_of_finite (fun i=>isOpen_lt continuous_const (Q.B i).continuous.norm))

private theorem compact_open_uniform_ball {C V:Set ℂ}(hC:IsCompact C)(hV:IsOpen V)(hCV:C⊆V):
    ∃δ>0,∀z∈C,ball z δ⊆V:=by
  by_cases hN:C.Nonempty
  · by_cases hVn:Vᶜ.Nonempty
    · obtain ⟨z,hz,hMin⟩:=hC.exists_isMinOn hN (continuous_infDist_pt Vᶜ).continuousOn
      let d:=infDist z Vᶜ
      have hd:0<d:=(hV.isClosed_compl.notMem_iff_infDist_pos hVn).1 (by simpa using hCV hz)
      refine ⟨d,hd,?_⟩
      intro x hx w hw
      by_contra hwV
      have h':infDist x Vᶜ≤dist x w:=infDist_le_dist_of_mem hwV
      have hDist:dist x w<d:=by rw[dist_comm];exact hw
      exact not_lt_of_ge ((hMin hx).trans h') hDist
    · refine ⟨1,one_pos,?_⟩
      intro x hx w hw;by_contra h;exact hVn ⟨w,h⟩
  · refine ⟨1,one_pos,?_⟩
    intro z hz;exact False.elim (hN ⟨z,hz⟩)

/-- Exact preservation of the compact unit core by the genuine
ambient central-band alignment. -/
theorem actual_round_core_image_subset {ι:Type*}[Fintype ι]{r ρ:ℝ}(P Q:RoundAtlas ι r)
    (H:ℂ≃ₜℂ)(hρ:1<ρ)(h:RoundBandAlignment P Q H ρ):
    MapsTo H (roundCore P) (roundCore Q):=by
  have hInv:1/ρ<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hρ
  have hA:∀w:ℂ,‖w‖=1→H (P.A.symm w)=Q.A.symm w:=by
    intro w hw
    have hA':P.A (P.A.symm w)=w:=P.A.apply_symm_apply _
    rw[h.1 _ (by rw[hA',hw];exact hInv.le) (by rw[hA',hw];exact hρ.le),patchOuter,hA']
  have hB:∀(i:ι)(w:ℂ),‖w‖=1→H ((P.B i).symm w)=(Q.B i).symm w:=by
    intro i w hw
    have hB':P.B i ((P.B i).symm w)=w:=(P.B i).apply_symm_apply _
    rw[h.2 i _ (by rw[hB',hw];exact hInv.le) (by rw[hB',hw];exact hρ.le),patchInner,hB']
  have hAC:=(actual_ambient_marked_disk_image H P.A Q.A zero_le_one hA).1
  have hBC(i:ι):=(actual_ambient_marked_disk_image H (P.B i) (Q.B i) zero_le_one (hB i)).2
  intro z hz
  refine ⟨?_,?_⟩
  · change H z∈{w:ℂ|‖Q.A w‖≤1}
    rw[←hAC];exact mem_image_of_mem H hz.1
  · intro i
    by_contra! hBad
    have hImg:H z∈H '' {p:ℂ|‖P.B i p‖<1}:=by rw[hBC i];exact hBad
    obtain ⟨w,hw,hW⟩:=hImg
    have he:w=z:=H.injective hW
    exact not_lt_of_ge (hz.2 i) (by simpa [he] using hw)

theorem actual_round_patch_local_piece_alternative {ι:Type*}[Fintype ι]{r ρ L:ℝ}
    (Q:RoundAtlas ι r)(hρ:1<ρ)(hρr:ρ<r)(hL:0≤L):
    ∃e>0,∃δ>0,∀(P:RoundAtlas ι r)(H:ℂ≃ₜℂ),
      RoundBandAlignment P Q H ρ→(∀x y,dist (H x) (H y)≤L*dist x y)→
      LocalPieceAlternative (pieDomain P.A P.B r) (pieDomain Q.A Q.B r)
        (roundPatch P Q H) e δ L:=by
  classical
  have hr:1<r:=hρ.trans hρr
  have hInv:1/ρ<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hρ
  have hInvR:1/r<1/ρ:=one_div_lt_one_div_of_lt (zero_lt_one.trans hρ) hρr
  obtain ⟨dA,hdA,hSepA⟩:=actual_fixed_contour_level_separation Q.A (one_div_nonneg.2 (zero_lt_one.trans hρ).le) zero_le_one (ne_of_lt hInv)
  choose dB hdB hSepB using fun i=>actual_fixed_contour_level_separation (Q.B i)
    zero_le_one (zero_lt_one.trans hρ).le (ne_of_lt hρ)
  let g:Option ι→ℝ:=fun e=>e.elim dA dB
  obtain ⟨j,_,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset (Option ι)) g (by simp)
  let d:=g j
  have hd:0<d:=by cases j with
    | none=>exact hdA
    | some i=>exact hdB i
  have hDA:d≤dA:=hmin none (by simp)
  have hDB(i:ι):d≤dB i:=hmin (some i) (by simp)
  let e:=d/(L+1)/2
  have he:0<e:=half_pos (div_pos hd (by linarith))
  have hEL:L*e<d:=by
    dsimp[e]
    have hdL:0<L+1:=by linarith
    have h:= (div_mul_cancel₀ d hdL.ne')
    nlinarith [div_pos hd hdL,mul_nonneg hL (div_pos hd hdL).le]
  obtain ⟨hC,hCV,hV⟩:=actual_round_core_compact Q hr
  obtain ⟨δ,hδ,hδC⟩:=compact_open_uniform_ball hC hV hCV
  refine ⟨e,he,δ,hδ,?_⟩
  intro P H h hLip S hS hScon hSdiam
  have hSb:IsBounded S:=by
    have hB:IsCompact {z:ℂ|‖P.A z‖≤r}:=by
      rw[coord_closedBall_image];exact (isCompact_closedBall _ _).image P.A.symm.continuous
    exact hB.isBounded.subset (fun z hz=>(hS hz).1.le)
  have hDist(x:ℂ)(hx:x∈S)(y:ℂ)(hy:y∈S):dist (H x) (H y)<d:=
    (hLip x y).trans_lt ((mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem hSb hx hy).trans hSdiam) hL).trans_lt hEL)
  have hAlignA(z:ℂ)(hz:1/ρ≤‖P.A z‖)(hz':‖P.A z‖≤ρ):‖Q.A (H z)‖=‖P.A z‖:=by
    rw[h.1 z hz hz',patchOuter,Q.A.apply_symm_apply]
  have hAlignB(i:ι)(z:ℂ)(hz:1/ρ≤‖P.B i z‖)(hz':‖P.B i z‖≤ρ):‖Q.B i (H z)‖=‖P.B i z‖:=by
    rw[h.2 i z hz hz',patchInner,(Q.B i).apply_symm_apply]
  by_cases hOuter:∃z∈S,1≤‖P.A z‖
  · left
    obtain ⟨z,hz,hz'⟩:=hOuter
    have hAll(w:ℂ)(hw:w∈S):1/ρ<‖P.A w‖:=by
      by_contra! hw'
      obtain ⟨u,hu,hu'⟩:=hScon.intermediate_value hw hz P.A.continuous.norm.continuousOn
        (show 1/ρ∈Icc ‖P.A w‖ ‖P.A z‖ from ⟨hw',hInv.le.trans hz'⟩)
      obtain ⟨v,hv,hv'⟩:=hScon.intermediate_value hw hz P.A.continuous.norm.continuousOn
        (show 1∈Icc ‖P.A w‖ ‖P.A z‖ from ⟨hw'.trans hInv.le,hz'⟩)
      have hU:‖Q.A (H u)‖=1/ρ:=(hAlignA u hu'.ge (hu'.le.trans (hInv.trans hρ).le)).trans hu'
      have hV':‖Q.A (H v)‖=1:=(hAlignA v (hInv.le.trans hv'.ge) (hv'.le.trans hρ.le)).trans hv'
      exact not_lt_of_ge (hDA.trans (hSepA _ _ hU hV')) (hDist u hu v hv)
    have hP:DifferentiableOn ℂ P.A S:=(actual_pie_forward_holomorphic P.A P.dA).mono
      (fun w hw=>⟨hInvR.trans (hAll w hw),(hS hw).1⟩)
    have hD:DifferentiableOn ℂ (Q.A.symm∘P.A) S:=Q.dA.comp hP
      (fun w hw=>⟨hInvR.trans (hAll w hw),(hS hw).1⟩)
    exact hD.congr (fun w hw=>roundPatch_extended_outer P Q hρ hρr H h (hAll w hw))
  · by_cases hInner:∃i:ι,∃z∈S,‖P.B i z‖≤1
    · left
      obtain ⟨i,z,hz,hz'⟩:=hInner
      have hAll(w:ℂ)(hw:w∈S):‖P.B i w‖<ρ:=by
        by_contra! hw'
        obtain ⟨u,hu,hu'⟩:=hScon.intermediate_value hz hw (P.B i).continuous.norm.continuousOn
          (show 1∈Icc ‖P.B i z‖ ‖P.B i w‖ from ⟨hz',hρ.le.trans hw'⟩)
        obtain ⟨v,hv,hv'⟩:=hScon.intermediate_value hz hw (P.B i).continuous.norm.continuousOn
          (show ρ∈Icc ‖P.B i z‖ ‖P.B i w‖ from ⟨hz'.trans hρ.le,hw'⟩)
        have hU:‖Q.B i (H u)‖=1:=(hAlignB i u (hInv.le.trans hu'.ge) (hu'.le.trans hρ.le)).trans hu'
        have hV':‖Q.B i (H v)‖=ρ:=(hAlignB i v ((hInv.trans hρ).le.trans hv'.ge) hv'.le).trans hv'
        exact not_lt_of_ge ((hDB i).trans (hSepB i _ _ hU hV')) (hDist u hu v hv)
      have hP:DifferentiableOn ℂ (P.B i) S:=(actual_pie_forward_holomorphic (P.B i) (P.dB i)).mono
        (fun w hw=>⟨(hS hw).2 i,(hAll w hw).trans hρr⟩)
      have hD:DifferentiableOn ℂ ((Q.B i).symm∘P.B i) S:=(Q.dB i).comp hP
        (fun w hw=>⟨(hS hw).2 i,(hAll w hw).trans hρr⟩)
      exact hD.congr (fun w hw=>roundPatch_extended_inner P Q hρ hρr H h (hAll w hw))
    · right
      have hCore:S⊆roundCore P:=by
        intro z hz
        refine ⟨(lt_of_not_ge (fun hn=>hOuter ⟨z,hz,hn⟩)).le,fun i=>?_⟩
        exact (lt_of_not_ge (fun hn=>hInner ⟨i,z,hz,hn⟩)).le
      have hEq(z:ℂ)(hz:z∈S):roundPatch P Q H z=H z:=
        roundPatch_core P Q H (hCore hz).1 (hCore hz).2
      have hImg:MapsTo H (roundCore P) (roundCore Q):=actual_round_core_image_subset P Q H hρ h
      exact ⟨fun z hz=>by rw[hEq z hz];exact hδC _ (hImg (hCore hz)),
        fun z hz w hw=>by rw[hEq z hz,hEq w hw];exact hLip z w⟩
end GeneralMultibrot.ActualB14PieceQc
