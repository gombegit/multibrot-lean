/-
Private general-degree Multibrot AL6.3. The actual global continuous
lift of a topological map preserving a compact lower end, with its true
integer deck index. The construction is the first half of the already
checked ActualSameMarkInclusionLift; the index is not prescribed and
no globally shared ordinary physical coordinate is required.
-/
module
public import GeneralMultibrot.ActualLowEndLiftDeck
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.ActualALLowEndTopologicalLift
set_option maxHeartbeats 1400000

theorem actual_low_end_topological_lift {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q F θ θ':ℂ→ℂ}{h k:ℝ}(A₀:UniversalEnd X N θ P h)(B:UniversalEnd Y N' θ' Q k)
    (hY:IsOpen Y)(Fc:ContinuousOn F X)(Fm:MapsTo F X Y)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O):
    ∃ e:ℤ,∃ T:ℂ→ℂ,ContinuousOn T (S h)∧MapsTo T (S h) (S k)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S h,T (z+1)=T z+e)∧
      ∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η:=by
  let A:=A₀.af
  obtain ⟨ε,hε,hInj⟩ := B.af.inj
  let r := min ε k/2
  have hr : 0<r := half_pos (lt_min hε B.af.h_pos)
  have hrε : r<ε := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_left _ _)
  have hrk : r<k := (half_lt_self (lt_min hε B.af.h_pos)).trans_le (min_le_right _ _)
  obtain ⟨O,hO,hOlow⟩ := B.onto (r/2) (half_pos hr)
  obtain ⟨δ,hδ,hFnear⟩ := hEnd O hO
  let τ := min δ h/2
  have hτ : 0<τ := half_pos (lt_min hδ A.h_pos)
  have hτδ : τ<δ := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_left _ _)
  have hτh : τ<h := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_right _ _)
  let a : ℂ := (τ/2:ℝ)*I
  have haτ : a∈S τ := by simp [a,S,hτ]
  have hτsub : S τ⊆S h := fun z hz=>⟨hz.1,hz.2.trans hτh⟩
  have ha : a∈S h := hτsub haτ
  have hF : ∀ z∈S τ,∃ b∈S (min (r/2) k),Q b=F (P z) := fun z hz=>
    hOlow ⟨hFnear z (hτsub hz) (hz.2.trans hτδ),Fm (A.maps (hτsub hz))⟩
  obtain ⟨b,hb,hQb⟩ := hF a haτ
  have hb' : b∈S k := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have hbLow : b.im<r/2 := hb.2.trans_le (min_le_left _ _)
  let D:=S h
  let a':D:=⟨a,ha⟩
  haveI:ContractibleSpace D:=(convex_S h).contractibleSpace ⟨a',a'.2⟩
  haveI:LocallyPathConnectedSpace D:=(isOpen_S h).locallyPathConnectedSpace
  let g:C(D,Y):=⟨fun z=>⟨F (P z),Fm (A.maps z.2)⟩,
    (continuousOn_iff_continuous_domRestrict.mp (Fc.comp A.diff.continuousOn A.maps)).subtype_mk _⟩
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=(B.af.actual_cover hY).existsUnique_continuousMap_lifts
    g a' ⟨b,hb'⟩ (Subtype.ext hQb)
  classical
  let T:ℂ→ℂ:=fun z=>if hz:z∈D then (L ⟨z,hz⟩:ℂ) else b
  have hVal(z:ℂ)(hz:z∈D):T z=L ⟨z,hz⟩:=dif_pos hz
  have Td:ContinuousOn T D:=by
    rw[continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun z=>(hVal z z.2).symm
  have Tm:MapsTo T D (S k):=fun z hz=>by rw[hVal z hz];exact (L _).2
  have Te:∀z∈S h,Q (T z)=F (P z):=by
    intro z hz;rw[hVal z hz];exact congrArg Subtype.val (congrFun hL ⟨z,hz⟩)
  have Ta:T a=b:=by rw[hVal a ha];exact congrArg Subtype.val hL0
  have hSmall : ∀ z∈S τ,(T z).im<r := by
    intro z hz
    by_contra! hz'
    have hCont : ContinuousOn (fun w=>(T w).im) (S τ) :=
      continuous_im.comp_continuousOn (Td.mono hτsub)
    obtain ⟨w,hw,hwr⟩ := (convex_S τ).isPreconnected.intermediate_value haτ hz hCont
      (show r∈Icc (T a).im (T z).im from ⟨by rw [Ta];linarith, hz'⟩)
    change (T w).im=r at hwr
    obtain ⟨v,hv,hvQ⟩ := hF w hw
    obtain ⟨n,hn⟩ := hInj (T w) (Tm (hτsub hw)) v ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
      (by rw [hwr];exact hrε) (lt_trans (hv.2.trans_le (min_le_left _ _)) (lt_trans (half_lt_self hr) hrε))
      ((Te _ (hτsub hw)).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rw [hwr] at he
    linarith [hv.2.trans_le (min_le_left (r/2) k)]
  have hLow : ∀ η>0,∃ δ'>0,∀ z∈S h,z.im<δ'→(T z).im<η := by
    intro η hη
    obtain ⟨O',hO',hO'low⟩ := B.onto (min η (r/2)) (lt_min hη (half_pos hr))
    obtain ⟨δ',hδ',hFnear'⟩ := hEnd O' hO'
    refine ⟨min δ' τ,lt_min hδ' hτ,?_⟩
    intro z hz hzi
    have hzτ : z∈S τ := ⟨hz.1,hzi.trans_le (min_le_right _ _)⟩
    obtain ⟨v,hv,hvQ⟩ := hO'low ⟨hFnear' _ hz (hzi.trans_le (min_le_left _ _)),Fm (A.maps hz)⟩
    have hvk : v∈S k := ⟨hv.1,hv.2.trans_le (min_le_right _ _)⟩
    have hvη : v.im<η := hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hvε : v.im<ε :=
      hv.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans ((half_lt_self hr).trans hrε)
    obtain ⟨n,hn⟩ := hInj (T z) (Tm hz) v hvk ((hSmall _ hzτ).trans hrε) hvε
      ((Te _ hz).trans hvQ.symm)
    have he := congrArg Complex.im hn
    simp only [Complex.add_im,Complex.intCast_im,add_zero] at he
    rwa [←he]
  have ha1 : a+1∈S τ := by simpa using CanonicalIdeal.add_mem haτ 1
  have hQ : Q (T a)=Q (T (a+1)) := by
    rw [Te _ ha,Te _ (hτsub ha1),A.period _ ha]
  obtain ⟨e,he⟩ := hInj (T a) (Tm ha) (T (a+1)) (Tm (hτsub ha1))
    ((hSmall _ haτ).trans hrε) ((hSmall _ ha1).trans hrε) hQ
  have hperiod : ∀ z∈S h,T (z+1)=T z+e := B.af.uniq (convex_S h).isPreconnected
    (Td.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [B.af.per (Tm hz) e,Te _ hz,Te _ (by simpa using CanonicalIdeal.add_mem hz 1),A.period _ hz])
    ha he
  exact ⟨e,T,Td,Tm,Te,hperiod,hLow⟩

end GeneralMultibrot.ActualALLowEndTopologicalLift
