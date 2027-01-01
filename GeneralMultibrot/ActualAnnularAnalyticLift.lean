/-
Actual marked analytic annular collar lifts. Fiber comparison uses the
full actual cyclic deck group and physical winding, not a guessed
branch of argument.
-/
module
public import GeneralMultibrot.AnalyticStripBoundaryMarking
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.TauCeti.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
noncomputable section
namespace GeneralMultibrot.ActualAnnularAnalyticLift
set_option maxHeartbeats 1000000

/-- Actual analytic embedded disk maps the concentric exp-circle with
positive winding one about the center, derived from its logarithmic
divided difference on the whole larger disk. -/
theorem analytic_disk_winding {m:ℂ→ℂ} {r b:ℝ} (hr:0<r) {s:ℂ}
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hs:s∈verticalStrip b) (hb:Real.exp (2*Real.pi*b)≤r) :
    ∃ L,WindingWitness (fun t:ℝ=>m (annularExp (s+(t:ℂ)*I))) (m 0) 1 L := by
  let D := ball (0:ℂ) r
  let g := dslope m 0
  have hg : DifferentiableOn ℂ g D := fun z hz=>
    ((hm.analyticAt (isOpen_ball.mem_nhds hz)).dslope 0).differentiableAt.differentiableWithinAt
  have h0D : (0:ℂ)∈D := mem_ball_self hr
  have hfac : ∀z:ℂ,z*g z=m z-m 0 := by
    intro z
    simpa [g,smul_eq_mul] using sub_smul_dslope m 0 z
  have hgn : 0∉g '' D := by
    rintro ⟨z,hz,hgz⟩
    by_cases hz0 : z=0
    · subst z
      have hn := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hm hi h0D
      exact hn (by simpa [g] using hgz)
    · have he := hfac z
      rw [hgz,mul_zero] at he
      exact hz0 (hi hz h0D (sub_eq_zero.mp he.symm))
  obtain ⟨G,hG,hGlog⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_ball _ _).isSimplyConnected ⟨0,h0D⟩) isOpen_ball hg hgn
  have hmap : MapsTo (fun t:ℝ=>annularExp (s+(t:ℂ)*I)) univ D := by
    intro t ht
    have he := (annularExp_maps (strip_add_real_deck hs t)).2
    exact mem_ball_zero_iff.mpr (he.trans_le hb)
  let L : ℝ→ℂ := fun t=>2*(Real.pi:ℂ)*(s+(t:ℂ)*I)+G (annularExp (s+(t:ℂ)*I))
  have hEcont : Continuous (fun t:ℝ=>annularExp (s+(t:ℂ)*I)) := by unfold annularExp; fun_prop
  refine ⟨L,⟨?_,?_,?_⟩⟩
  · exact (by fun_prop : Continuous (fun t:ℝ=>2*(Real.pi:ℂ)*(s+(t:ℂ)*I))).continuousOn.add
      (hG.continuousOn.comp hEcont.continuousOn (fun t _=>hmap (mem_univ t)))
  · intro t ht
    change exp (2*(Real.pi:ℂ)*(s+(t:ℂ)*I)+G (annularExp (s+(t:ℂ)*I)))=_
    rw [exp_add]
    change annularExp (s+(t:ℂ)*I)*exp (G (annularExp (s+(t:ℂ)*I)))=_
    rw [show exp (G (annularExp (s+(t:ℂ)*I)))=g (annularExp (s+(t:ℂ)*I)) from hGlog (hmap (mem_univ t))]
    exact hfac _
  · change 2*(Real.pi:ℂ)*(s+(1:ℝ)*I)+G (annularExp (s+(1:ℝ)*I))=
      2*(Real.pi:ℂ)*(s+(0:ℝ)*I)+G (annularExp (s+(0:ℝ)*I))+(1:ℕ)*(2*(Real.pi:ℂ)*I)
    simp [annularExp_period]
    ring

/-- Exactly oriented true strip lift of a physical analytic collar
with winding one and exact geometric fibers. -/
theorem actual_marked_annular_lift {R E:ℂ→ℂ} {h m:ℝ} {X:Set ℂ} {q:ℂ}
    (A:AnnularStripCover h X R)
    (hRsurj:∀y∈X,∃z∈verticalStrip h,R z=y)
    (hRfib:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hRq:∀z∈verticalStrip h,R z≠q)
    (hRW:∀z∈verticalStrip h,∃L,WindingWitness (fun t:ℝ=>R (z+(t:ℂ)*I)) q 1 L)
    (hEd:DifferentiableOn ℂ E (verticalStrip m))
    (hEm:MapsTo E (verticalStrip m) X)
    (hEp:∀z∈verticalStrip m,E (z+I)=E z)
    (hEfib:∀z∈verticalStrip m,∀w∈verticalStrip m,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I)
    {s:ℂ} (hs:s∈verticalStrip m)
    {L:ℝ→ℂ} (hEW:WindingWitness (fun t:ℝ=>E (s+(t:ℂ)*I)) q 1 L) :
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (verticalStrip m) ∧ InjOn T (verticalStrip m) ∧
      MapsTo T (verticalStrip m) (verticalStrip h) ∧
      (∀z∈verticalStrip m,R (T z)=E z) ∧
      ∀z∈verticalStrip m,∀n:ℤ,T (z+(n:ℂ)*I)=T z+(n:ℂ)*I := by
  obtain ⟨a,ha,he⟩ := hRsurj _ (hEm hs)
  obtain ⟨K,hK⟩ := hRW a ha
  have hc : ContinuousOn (fun t:ℝ=>E (s+(t:ℂ)*I)) (Icc (0:ℝ) 1) :=
    hEd.continuousOn.comp (by fun_prop) (fun t _=>strip_add_real_deck hs t)
  have hmap : MapsTo (fun t:ℝ=>E (s+(t:ℂ)*I)) (Icc (0:ℝ) 1) X :=
    fun t _=>hEm (strip_add_real_deck hs t)
  obtain ⟨γ,hγ⟩ := mark_loop_from_actual_windings A hRq ha hK hRfib hc hmap (hEp s hs) ha he hEW
  obtain ⟨T,hTd,hTm,hTE,_,hp⟩ := annular_turn_lift A hEd hEm hEp hs hγ
  have hp' : ∀z∈verticalStrip m,T (z+I)=T z+I := fun z hz=>by simpa using hp z hz
  have hper : ∀z∈verticalStrip m,∀n:ℤ,T (z+(n:ℂ)*I)=T z+(n:ℂ)*I :=
    fun z hz n=>extend_log_deck_int hp' hz n
  refine ⟨T,hTd,?_,hTm,hTE,hper⟩
  intro z hz w hw hzw
  obtain ⟨n,hn⟩ := hEfib z hz w hw (by rw [←hTE z hz,←hTE w hw,hzw])
  have he' : T z=T z+(n:ℂ)*I := by rw [← hper z hz n,←hn,hzw]
  have hn' : (n:ℂ)=0 := (mul_eq_zero.mp (by linear_combination -he' : (n:ℂ)*I=0)).resolve_right Complex.I_ne_zero
  have hn0 : n=0 := by exact_mod_cast hn'
  simpa [hn0] using hn.symm

/-- Any oriented lift of a physical collar uniformly approaching the inner
continuum approaches Re=0 uniformly in the strip coordinate. -/
theorem actual_low_lift_approach {K X:Set ℂ} {R E T:ℂ→ℂ} {h m:ℝ}
    (hRfib:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hOnto:∀t>0,∃O∈𝓝ˢ K,O∩X⊆R '' verticalStrip (min t h))
    (hEm:MapsTo E (verticalStrip m) X)
    (hTm:MapsTo T (verticalStrip m) (verticalStrip h))
    (hTE:∀z∈verticalStrip m,R (T z)=E z)
    (hEnd:∀O∈𝓝ˢ K,∃δ>0,∀z∈verticalStrip m,z.re<δ→E z∈O) :
    ∀ε>0,∃δ>0,∀z∈verticalStrip m,z.re<δ→(T z).re<ε := by
  intro ε hε
  obtain ⟨O,hO,hsub⟩ := hOnto ε hε
  obtain ⟨δ,hδ,hnear⟩ := hEnd O hO
  refine ⟨δ,hδ,?_⟩
  intro z hz hzδ
  obtain ⟨w,hw,hew⟩ := hsub ⟨hnear z hz hzδ,hEm hz⟩
  have hw' : w∈verticalStrip h := ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩
  obtain ⟨n,hn⟩ := hRfib w hw' (T z) (hTm hz) (hew.trans (hTE z hz).symm)
  rw [hn]
  simp only [Complex.add_re,Complex.mul_re,Complex.intCast_im,Complex.I_im,Complex.I_re,mul_zero,zero_mul,sub_self,add_zero]
  exact hw.2.trans_le (min_le_left _ _)

end GeneralMultibrot.ActualAnnularAnalyticLift
