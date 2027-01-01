/- Actual S4 common analytic sheet atlas on the SAME original
measured canonical horizontal family. All full marked
coordinates have D.R i identically, not a new rectangle. The
atlas retains the exact physical covering lifts, disjoint
central supports, and literal full-rectangle unit gains.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALSheetMetricAggregate
public import GeneralMultibrot.ActualMarkedFullSheetGain
public import GeneralMultibrot.ActualFineRectangleLifts
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualFineRectangleLifts GeneralMultibrot.ActualMarkedFullSheetGain
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualALSheetMetricAggregate
namespace GeneralMultibrot.ActualALWideSheetAtlas
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
  {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys Y N P h}
  (a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(hSame:∀i,D.R i=(M i).M.R)
variable (I:Finset (Fin m))
variable {a} in
def trim(i:I):Set ℂ:=Ioo (1:ℝ) ((M i.val).M.R.W-1) ×ℂ Ioo 0 1
def k(i:I):ℂ→ℂ:=P (a i.val).e∘(M i.val).M.R.Φ

include hSame in
theorem actual_trim_image_same (i:I)(hw:2<(M i.val).M.R.W):
    k a M I i '' trim M I i=D.q i.val '' Bx (D.X i.val):=by
  have hWidth:D.X i.val=(M i.val).M.R.W-2:=by rw[D.width_eq,hSame,max_eq_right (by linarith)]
  ext z;constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v-1,?_ ,?_⟩
    · rw[hWidth]
      exact ⟨⟨by simp only[sub_re,one_re]; exact sub_pos.mpr hv.1.1,
        by simp only[sub_re,one_re];linarith[hv.1.2]⟩,by simpa using hv.2⟩
    · rw[D.chart_eq,hSame,sub_add_cancel]
      rfl
  · rintro ⟨v,hv,rfl⟩
    rw[hWidth] at hv
    refine ⟨v+1,?_ ,?_⟩
    · exact ⟨⟨by simp;linarith[hv.1.1],by simp;linarith[hv.1.2]⟩,by simpa using hv.2⟩
    · rw[D.chart_eq,hSame]
      rfl

variable {X:Set ℂ}{F:ℂ→ℂ}{e:ℕ}

structure WideSheetFamily where
  Q:I→Fin e→ℂ→ℂ
  L:I→Fin e→ℂ→ℂ
  ρ:I→Fin e→ℂ→ℝ≥0∞
  trimLift:∀i j,DifferentiableOn ℂ (Q i j) (trim M I i)∧MapsTo (Q i j) (trim M I i) X∧
    InjOn (Q i j) (trim M I i)∧∀z∈trim M I i,F (Q i j z)=k a M I i z
  disj:∀i,Pairwise fun j l=>Disjoint (Q i j '' trim M I i) (Q i l '' trim M I i)
  full:∀i,(⋃j,Q i j '' trim M I i)=X∩F⁻¹'(k a M I i '' trim M I i)
  fullLift:∀i j,DifferentiableOn ℂ (L i j) (Bx (M i.val).M.R.W)∧
    MapsTo (L i j) (Bx (M i.val).M.R.W) X∧
    (∀z∈Bx (M i.val).M.R.W,F (L i j z)=k a M I i z)∧EqOn (L i j) (Q i j) (trim M I i)
  metricMeas:∀i j,Measurable (ρ i j)
  metricArea:∀i j,∫⁻z,(ρ i j z)^2=ENNReal.ofReal ((M i.val).M.R.W-2)
  metricOut:∀i j z,z∉Q i j '' trim M I i→ρ i j z=0
  gain:∀i,∀{u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u (Ioo 0 1))(gd:DifferentiableOn ℝ g (Ioo 0 1))
    (um:MapsTo u (Ioo 0 1) (Bx (M i.val).M.R.W))(gm:MapsTo g (Ioo 0 1) X),
    (∀t∈Ioo (0:ℝ) 1,F (g t)=k a M I i (u t))→
    ∀{x y:ℝ},x∈Icc 2 ((M i.val).M.R.W-2)→
      Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))→Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))→
      ∃j:Fin e,(∀t∈Ioo (0:ℝ) 1,g t=L i j (u t))∧1≤length (smoothCurve g gd.continuousOn) (ρ i j)

theorem actual_wide_sheet_family (hw:∀i:I,5<(M i.val).M.R.W)
    (hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    (hFib:∀w∈Y,{z:ℂ|z∈X∧F z=w}.Finite∧{z:ℂ|z∈X∧F z=w}.ncard=e):
    Nonempty (WideSheetFamily (X:=X) (F:=F) (e:=e) a M I):=by
  classical
  have hEach(i:I):∃Q:Fin e→ℂ→ℂ,
      (∀j,DifferentiableOn ℂ (Q j) (trim M I i)∧MapsTo (Q j) (trim M I i) X∧
        InjOn (Q j) (trim M I i)∧∀z∈trim M I i,F (Q j z)=k a M I i z)∧
      (∀j l,j≠l→Disjoint (Q j '' trim M I i) (Q l '' trim M I i))∧
      (⋃j,Q j '' trim M I i)=X∩F⁻¹'(k a M I i '' trim M I i):=by
    let W:ℝ:=(M i.val).M.R.W
    let Z:=trim M I i
    have hZsub:Z⊆Bx W:=fun w hw' =>⟨⟨by linarith[hw'.1.1],by linarith[hw'.1.2]⟩,hw'.2⟩
    have hZo:IsOpen Z:=(isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
    have hZc:Convex ℝ Z:=((convex_Ioo 1 (W-1)).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
    have hd:DifferentiableOn ℂ (k a M I i) Z:=
      ((H.af (a i.val).e).diff.comp (M i.val).M.R.q.d (M i.val).M.R.q.m).mono hZsub
    have hm:MapsTo (k a M I i) Z Y:=((H.af (a i.val).e).maps.comp (M i.val).M.R.q.m).mono_left hZsub
    have hi:InjOn (k a M I i) Z:=fun z hz v hv heq=>meet_self H (M i.val).M.R (hZsub hz) (hZsub hv) hz.1 hv.1 heq
    let z₀:ℂ:=(W/2:ℝ)+(1/2:ℝ)*Complex.I
    have hz₀:z₀∈Z:=by
      have hW:5<W:=hw i
      change z₀.re∈Ioo 1 (W-1)∧z₀.im∈Ioo 0 1
      simp only [z₀,mem_Ioo,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,add_im,mul_im,
        mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add]
      constructor <;> constructor <;> linarith
    exact actual_complete_rectangle_sheet_family hZo hZc hX Fd Fn Fm Fc hd hm hi hz₀
      (hFib _ (hm hz₀)).1 (hFib _ (hm hz₀)).2
  choose Q hQ hDis hFull using hEach
  have hMetric(i:I):=actual_complete_sheet_family_unit_gain (M i.val).M (hw i) hX Fd Fn Fm Fc
    (Q i) (hQ i) (hFull i)
  choose L ρ hL hG using hMetric
  exact ⟨⟨Q,L,ρ,hQ,hDis,hFull,
    fun i j=>⟨(hL i j).1,(hL i j).2.1,(hL i j).2.2.1,(hL i j).2.2.2.1⟩,
    fun i j=>(hL i j).2.2.2.2.1,
    fun i j=>(hL i j).2.2.2.2.2.1,
    fun i j=>(hL i j).2.2.2.2.2.2,hG⟩⟩

/-- Actual global disjointness on the true lifted central
supports, INCLUDING different source rectangle labels. It
follows from the literal return equation and the original
D.rect disjointness, not from disjoint entire untrimmed lifts. -/
def physicalSheetAtlas (hw:∀i:I,5<(M i.val).M.R.W)
    (A:WideSheetFamily (X:=X) (F:=F) (e:=e) a M I):
    SheetAtlas (X:=D.X) (J:=I×Fin e) where
  label j:=j.1.val
  U j:=A.Q j.1 j.2 '' trim M I j.1
  disjoint:=by
    intro i j hij
    by_cases he:i.1=j.1
    · have hj:i.2≠j.2:=fun hn=>hij (Prod.ext he hn)
      obtain ⟨i',u⟩:=i
      obtain ⟨j',v⟩:=j
      dsimp at he hj ⊢
      subst j'
      exact A.disj i' hj
    · apply disjoint_left.2
      rintro z ⟨u,hu,he₀⟩ ⟨v,hv,he₁⟩
      have h0:F z∈D.q i.1.val '' Bx (D.X i.1.val):=by
        rw[←actual_trim_image_same a D M hSame I i.1 (by linarith[hw i.1]),←he₀,(A.trimLift i.1 i.2).2.2.2 u hu]
        exact mem_image_of_mem _ hu
      have h1:F z∈D.q j.1.val '' Bx (D.X j.1.val):=by
        rw[←actual_trim_image_same a D M hSame I j.1 (by linarith[hw j.1]),←he₁,(A.trimLift j.1 j.2).2.2.2 v hv]
        exact mem_image_of_mem _ hv
      exact disjoint_left.1 (D.rect.disj i.1.val j.1.val (fun he'=>he (Subtype.ext he'))) h0 h1
  ρ j:=A.ρ j.1 j.2
  meas j:=A.metricMeas j.1 j.2
  area j:=by
    rw[A.metricArea j.1 j.2,D.width_eq,hSame,max_eq_right (by linarith[hw j.1])]
  zero j:=A.metricOut j.1 j.2

end GeneralMultibrot.ActualALWideSheetAtlas
