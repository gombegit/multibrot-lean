/- Exact selected terminal strip compact-thickening and simultaneous
finite physical cutoff, narrow verified geometry only. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
namespace GeneralMultibrot.ActualPrimitivePseudoNarrowFarRectangle
set_option maxHeartbeats 2800000

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)

include H in
/-- Every compact subinterval of the actual selected ideal far
interval has its whole narrow upper rectangle mapped to any prescribed
low terminal strip height. This is uniform by compact thickening,
not a presumed boundary function continuity. -/
theorem actual_far_rectangle_low (a:Arc P h){l r k:ℝ}(hJ:Icc l r⊆a.J)(hk:0<k):
    ∃δ>0,∀z∈S (h a.e),z.re∈Icc l r→h a.e-δ<z.im→(a.T z).im<k:=by
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  let Q:Set ℂ:={z|z.im<k}
  have hQo:IsOpen Q:=isOpen_lt continuous_im continuous_const
  let D:Set ℂ:=(fun x:ℝ=>(x:ℂ)+(h a.e:ℂ)*I) '' Icc l r
  have hD:IsCompact D:=isCompact_Icc.image (by fun_prop)
  let V:Set ℂ:=interior ((a.T ⁻¹' Q)∪(S (h a.e))ᶜ)
  have hDV:D⊆V:=by
    rintro z ⟨x,hx,rfl⟩
    have hxJ:x∈Jv (h a.e) (h a.f) a.T:=hJ hx
    obtain ⟨y,hy⟩:=C.lim_up a.L.m hxJ
    have hyQ:(y:ℂ)∈Q:=by simp [Q,hk]
    have hNear:=hy.eventually (hQo.mem_nhds hyQ)
    obtain ⟨W,hW,hWT⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
    apply mem_interior_iff_mem_nhds.2
    refine mem_of_superset hW fun w hw=>?_ 
    by_cases hwS:w∈S (h a.e)
    · exact Or.inl (hWT ⟨hw,hwS⟩)
    · exact Or.inr hwS
  obtain ⟨δ,hδ,hThick⟩:=hD.exists_thickening_subset_open isOpen_interior hDV
  refine ⟨δ,hδ,fun z hz hx hy=>?_⟩
  have hNear:z∈Metric.thickening δ D:=by
    refine Metric.mem_thickening_iff.2 ⟨(z.re:ℂ)+(h a.e:ℂ)*I,⟨z.re,hx,rfl⟩,?_⟩
    rw [dist_eq_norm,show z-((z.re:ℂ)+(h a.e:ℂ)*I)=((z.im-h a.e:ℝ):ℂ)*I by apply Complex.ext <;> simp,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonpos (sub_nonpos.2 hz.2.le)]
    linarith
  exact (interior_subset (hThick hNear)).resolve_right (fun he=>he hz)

end GeneralMultibrot.ActualPrimitivePseudoNarrowFarRectangle
open GeneralMultibrot.ActualPrimitivePseudoNarrowFarRectangle
namespace GeneralMultibrot.ActualPrimitivePseudoNarrowFarCutoff
/-- Finite simultaneous far-rectangle and middle-band cutoff.
Each test may involve its own set of selected orientations and
metric trim epsilon. The same actual `Lsmall` works for every
such test and for every original endpoint. -/
theorem actual_finite_uniform_end_cutoffs {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    {ξ:Type}[Fintype ξ](e:ξ→Option (Fin p))(ε:ξ→ℝ)(hε:∀j,0<ε j)
    {κ:ξ→Type}[∀j,Fintype (κ j)](b:∀j,κ j→Arc P h)(l r:∀j,κ j→ℝ)
    (hBE:∀j i,(b j i).e=e j)(hJ:∀j i,Icc (l j i) (r j i)⊆(b j i).J):
    ∃δ:ℝ,0<δ∧(∀i,δ<h i/2∧δ≤L.k i)∧(∀j,δ≤ε j*h (e j))∧
      (∀j i,∀w∈S (h (b j i).e),w.re∈Icc (l j i) (r j i)→h (b j i).e-δ<w.im→
        (b j i).T w∈S (L.k (b j i).f))∧
      ∃Lsmall:LowSystem H,(∀i,Lsmall.k i<δ)∧
      ∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im:=by
  classical
  choose far hfar hFar using fun (j:ξ) (i:κ j)=>actual_far_rectangle_low H (b j i) (hJ j i) (L.pos _)
  obtain ⟨δ₁,hδ₁,hD₁⟩:=actual_common_positive_height (fun i:Option (Fin p)=>min (h i/4) (L.k i)) (fun i=>lt_min (div_pos (H.pos _) (by norm_num)) (L.pos _))
  obtain ⟨δ₂,hδ₂,hD₂⟩:=actual_common_positive_height (fun j=>ε j*h (e j)) (fun j=>mul_pos (hε _) (H.pos _))
  obtain ⟨δ₃,hδ₃,hD₃⟩:=actual_common_positive_height (fun j:Sigma κ=>far j.1 j.2) (fun j=>hfar _ _)
  let δ:=min δ₁ (min δ₂ δ₃)
  have hδ:0<δ:=lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδA:∀i,δ<h i/2∧δ≤L.k i:=fun i=>⟨((min_le_left _ _).trans ((hD₁ i).trans (min_le_left _ _))).trans_lt (by linarith [H.pos i]),
    (min_le_left _ _).trans ((hD₁ i).trans (min_le_right _ _))⟩
  have hδE:∀j,δ≤ε j*h (e j):=fun j=>((min_le_right _ _).trans (min_le_left _ _)).trans (hD₂ j)
  have hδF:∀j i,δ≤far j i:=fun j i=>((min_le_right _ _).trans (min_le_right _ _)).trans (hD₃ ⟨j,i⟩)
  refine ⟨δ,hδ,hδA,hδE,?_,?_⟩
  · intro j i w hw hx hy
    exact ⟨((b j i).L.m hw).1,hFar j i w hw hx (by linarith [hδF j i])⟩
  · obtain ⟨Lsmall,hS,hSmall⟩:=actual_thin_ends_avoid_all_middle D H E (fun _=>δ) (fun i=>⟨hδ,(hδA i).1⟩)
    exact ⟨Lsmall,hS,hSmall⟩

end GeneralMultibrot.ActualPrimitivePseudoNarrowFarCutoff
