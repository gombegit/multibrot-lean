/-
Reconstructed general-degree Multibrot. A genuine continuous
cover between the two punctured physical domains identifies their
actual simply connected universal strips homeomorphically. The
reverse universal lift is constructed through the covering first,
then through the source strip; no common global period assumption.
-/
module
public import GeneralMultibrot.CanonicalAF
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity
public import GeneralMultibrot.CanonicalStripAutomorphism
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
@[expose] public section
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveTopologicalPeripheralLift
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal

/-- A true covering admits continuous lifts over an ordinary
simply connected open convex domain. No periodicity is required. -/
theorem actual_cover_continuous_lift {Y Y' D : Set ℂ} {F g : ℂ→ℂ}
    (hD : IsOpen D) (hDc : Convex ℝ D)
    (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    (gc : ContinuousOn g D) (gm : MapsTo g D Y')
    {a b : ℂ} (ha : a∈D) (hb : b∈Y) (he : F b=g a) :
    ∃ L : ℂ→ℂ,ContinuousOn L D∧MapsTo L D Y∧
      (∀ z∈D,F (L z)=g z)∧L a=b := by
  have : ContractibleSpace D := hDc.contractibleSpace ⟨a,ha⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let gD : C(D,Y') := ⟨fun z=>⟨g z,gm z.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp gc).subtype_mk _⟩
  obtain ⟨L,⟨hL0,hL⟩,-⟩ := Fc.existsUnique_continuousMap_lifts gD
    ⟨a,ha⟩ ⟨b,hb⟩ (Subtype.ext he)
  classical
  let G : ℂ→ℂ := fun z=>if hz : z∈D then (L ⟨z,hz⟩:ℂ) else b
  have hG (z : ℂ) (hz : z∈D) : G z=(L ⟨z,hz⟩:ℂ) := dite_eq_left hz
  have hGc : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun z=>(hG z z.2).symm
  have hGm : MapsTo G D Y := fun z hz=>by rw [hG z hz];exact (L _).2
  have hFG : ∀ z∈D,F (G z)=g z := fun z hz=>by
    rw [hG z hz];exact congrArg Subtype.val (congrFun hL ⟨z,hz⟩)
  exact ⟨G,hGc,hGm,hFG,by rw [hG a ha,hL0]⟩

/-- A chosen lift of an honest cover of marked punctured domains is
globally one-to-one and onto their actual universal strips. Unlike an
assumed degree-two marking, the construction works for any finite
or infinite sheeted genuine covering. -/
theorem actual_cover_topological_universal_strips_equiv {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q F : ℂ→ℂ} {h h' : ℝ} (A : AF Y N P h) (B : AF Y' N' Q h')
    (hY : IsOpen Y) (hY' : IsOpen Y') (Fd : ContinuousOn F Y) (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    {a b : ℂ} (ha : a∈S h) (hb : b∈S h') (he : Q b=F (P a)) :
    ∃ T R : ℂ→ℂ,ContinuousOn T (S h)∧ContinuousOn R (S h')∧
      MapsTo T (S h) (S h')∧MapsTo R (S h') (S h)∧
      (∀ z∈S h,Q (T z)=F (P z))∧
      (∀ z∈S h',F (P (R z))=Q z)∧
      (∀ z∈S h,R (T z)=z)∧(∀ z∈S h',T (R z)=z)∧T a=b∧R b=a := by
  obtain ⟨T,Td,Tm,Te,Ta⟩ := actual_cover_continuous_lift (isOpen_S h) (convex_S h)
    (show MapsTo Q (S h') Y' from B.maps) (B.actual_cover hY')
    (Fd.comp A.diff.continuousOn A.maps) (Fm.comp A.maps) ha hb he
  obtain ⟨L,Ld,Lm,Le,Lb⟩ := actual_cover_continuous_lift (isOpen_S h') (convex_S h') Fm Fc
    B.diff.continuousOn B.maps hb (A.maps ha) he.symm
  obtain ⟨R,Rd,Rm,Re,Rb⟩ := actual_cover_continuous_lift (isOpen_S h') (convex_S h')
    (show MapsTo P (S h) Y from A.maps) (A.actual_cover hY)
    Ld Lm hb ha Lb.symm
  have hTR : ∀ z∈S h',T (R z)=z := B.uniq (convex_S h').isPreconnected
    (Td.comp Rd Rm) continuous_id.continuousOn (Tm.comp Rm)
    (fun z hz=>by
      rw [Te _ (Rm hz)]
      change F (P (R z))=Q z
      rw [Re z hz,Le z hz]) hb (by rw [Rb,Ta])
  have hLTP : ∀ z∈S h,L (T z)=P z := by
    have : PreconnectedSpace (S h) := isPreconnected_iff_preconnectedSpace.mp (convex_S h).isPreconnected
    let g₁ : S h→Y := fun z=>⟨L (T z),Lm (Tm z.2)⟩
    let g₂ : S h→Y := fun z=>⟨P z,A.maps z.2⟩
    have hg₁ : Continuous g₁ :=
      (continuousOn_iff_continuous_domRestrict.mp (Ld.comp Td Tm)).subtype_mk _
    have hg₂ : Continuous g₂ :=
      (continuousOn_iff_continuous_domRestrict.mp A.diff.continuousOn).subtype_mk _
    have hcomp : Fm.restrict∘g₁=Fm.restrict∘g₂ := by
      funext z
      apply Subtype.ext
      exact (Le _ (Tm z.2)).trans (Te _ z.2)
    have hbase : g₁ ⟨a,ha⟩=g₂ ⟨a,ha⟩ := by
      apply Subtype.ext
      change L (T a)=P a
      rw [Ta,Lb]
    have hEq := Fc.eq_of_comp_eq hg₁ hg₂ hcomp ⟨a,ha⟩ hbase
    intro z hz
    exact congrArg Subtype.val (congrFun hEq ⟨z,hz⟩)
  have hRT : ∀ z∈S h,R (T z)=z := A.uniq (convex_S h).isPreconnected
    (Rd.comp Td Tm) continuous_id.continuousOn (Rm.comp Tm)
    (fun z hz=>by rw [Re _ (Tm hz),hLTP z hz]) ha (by rw [Ta,Rb])
  exact ⟨T,R,Td,Rd,Tm,Rm,Te,fun z hz=>by rw [Re z hz,Le z hz],hRT,hTR,Ta,Rb⟩

/-- Genuine cover lift. It is selected at the actual mapped low
physical source point; therefore it preserves the designated target
low end uniformly, and the global deck index is a nonzero integer.
The absolute degree is subsequently read from the true physical local
covering multiplicity, not from global cycle length. -/
theorem actual_topological_cover_forward_low {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q F θ : ℂ→ℂ} {h k : ℝ}
    (A : AF Y N P h) (B : UniversalEnd Y' N' θ Q k)
    (hY : IsOpen Y) (hY' : IsOpen Y') (Fd : ContinuousOn F Y) (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    (hEnd : ∀ O∈N',∃ δ>0,∀ z∈S h,z.im<δ→F (P z)∈O) :
    ∃ T R : ℂ→ℂ,∃ e : ℤ,e≠0∧
      ContinuousOn T (S h)∧ContinuousOn R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀ z∈S h,Q (T z)=F (P z))∧(∀ z∈S k,F (P (R z))=Q z)∧
      (∀ z∈S h,R (T z)=z)∧(∀ z∈S k,T (R z)=z)∧
      (∀ z∈S h,T (z+1)=T z+e)∧
      (∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε) := by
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
  obtain ⟨T,R,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,Ta,Rb⟩ :=
    actual_cover_topological_universal_strips_equiv A B.af hY hY' Fd Fm Fc ha hb' hQb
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
  have hne : e≠0 := by
    intro hzero
    have he' := hperiod a ha
    rw [hzero,Int.cast_zero,add_zero] at he'
    have hEq := congrArg R he'
    rw [hRT _ (hτsub ha1),hRT _ ha] at hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
  exact ⟨T,R,e,hne,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,hperiod,hLow⟩

end GeneralMultibrot.ActualPrimitiveTopologicalPeripheralLift
