/-
Private general-degree Multibrot. A genuine noncritical holomorphic
cover between the two punctured physical domains identifies their
actual simply connected universal strips biholomorphically. The
reverse universal lift is constructed through the covering first,
then through the source strip; no common global period assumption.
-/
module
public import GeneralMultibrot.CanonicalAF
public import GeneralMultibrot.CanonicalStripAutomorphism

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.BoundedUniversalCoverCore (hol_lift)

/-- A true analytic covering admits holomorphic lifts over an ordinary
simply connected open convex domain. No periodicity is required. -/
theorem actual_cover_hol_lift {Y Y' D : Set ℂ} {F g : ℂ→ℂ}
    (hY : IsOpen Y) (hD : IsOpen D) (hDc : Convex ℝ D)
    (Fd : DifferentiableOn ℂ F Y) (Fder : ∀ z∈Y,deriv F z≠0)
    (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    (gd : DifferentiableOn ℂ g D) (gm : MapsTo g D Y')
    {a b : ℂ} (ha : a∈D) (hb : b∈Y) (he : F b=g a) :
    ∃ L : ℂ→ℂ,DifferentiableOn ℂ L D∧MapsTo L D Y∧
      (∀ z∈D,F (L z)=g z)∧L a=b := by
  have : ContractibleSpace D := hDc.contractibleSpace ⟨a,ha⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let gD : C(D,Y') := ⟨fun z=>⟨g z,gm z.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp gd.continuousOn).subtype_mk _⟩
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
  exact ⟨G,hol_lift hD hY Fd Fder hGc hGm gd hFG,hGm,hFG,by rw [hG a ha,hL0]⟩

/-- A chosen lift of an honest cover of marked punctured domains is
globally one-to-one and onto their actual universal strips. Unlike an
assumed degree-two marking, the construction works for any finite
or infinite sheeted genuine covering. -/
theorem actual_cover_universal_strips_equiv {Y Y' : Set ℂ} {N N' : Filter ℂ}
    {P Q F : ℂ→ℂ} {h h' : ℝ} (A : AF Y N P h) (B : AF Y' N' Q h')
    (hY : IsOpen Y) (Fd : DifferentiableOn ℂ F Y)
    (Fder : ∀ z∈Y,deriv F z≠0) (Fm : MapsTo F Y Y') (Fc : IsCoveringMap Fm.restrict)
    {a b : ℂ} (ha : a∈S h) (hb : b∈S h') (he : Q b=F (P a)) :
    ∃ T R : ℂ→ℂ,DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S h')∧
      MapsTo T (S h) (S h')∧MapsTo R (S h') (S h)∧
      (∀ z∈S h,Q (T z)=F (P z))∧
      (∀ z∈S h',F (P (R z))=Q z)∧
      (∀ z∈S h,R (T z)=z)∧(∀ z∈S h',T (R z)=z)∧T a=b∧R b=a := by
  obtain ⟨T,Td,Tm,Te,Ta⟩ := B.lift (S h) (isOpen_S h) (convex_S h)
    (F∘P) (Fd.comp A.diff A.maps) (Fm.comp A.maps) a ha b hb he
  obtain ⟨L,Ld,Lm,Le,Lb⟩ := actual_cover_hol_lift hY (isOpen_S h') (convex_S h') Fd Fder Fm Fc
    B.diff B.maps hb (A.maps ha) he.symm
  obtain ⟨R,Rd,Rm,Re,Rb⟩ := A.lift (S h') (isOpen_S h') (convex_S h')
    L Ld Lm b hb a ha Lb.symm
  have hTR : ∀ z∈S h',T (R z)=z := B.uniq (convex_S h').isPreconnected
    (Td.continuousOn.comp Rd.continuousOn Rm) continuous_id.continuousOn (Tm.comp Rm)
    (fun z hz=>by
      rw [Te _ (Rm hz)]
      change F (P (R z))=Q z
      rw [Re z hz,Le z hz]) hb (by rw [Rb,Ta])
  have hLTP : ∀ z∈S h,L (T z)=P z := by
    have : PreconnectedSpace (S h) := isPreconnected_iff_preconnectedSpace.mp (convex_S h).isPreconnected
    let g₁ : S h→Y := fun z=>⟨L (T z),Lm (Tm z.2)⟩
    let g₂ : S h→Y := fun z=>⟨P z,A.maps z.2⟩
    have hg₁ : Continuous g₁ :=
      (continuousOn_iff_continuous_domRestrict.mp (Ld.continuousOn.comp Td.continuousOn Tm)).subtype_mk _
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
    (Rd.continuousOn.comp Td.continuousOn Tm) continuous_id.continuousOn (Rm.comp Tm)
    (fun z hz=>by rw [Re _ (Tm hz),hLTP z hz]) ha (by rw [Ta,Rb])
  exact ⟨T,R,Td,Rd,Tm,Rm,Te,fun z hz=>by rw [Re z hz,Le z hz],hRT,hTR,Ta,Rb⟩

end GeneralMultibrot.CanonicalIdeal
