/- Physical target atlas for the exact canonical low collars of the
corrected cycle. Its chart is literally the same original P_i, not
a re-selected annular model. It determines actual fine boundary
height and side. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure
public import GeneralMultibrot.ActualPrimitivePseudoActualRim
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod GeneralMultibrot.ActualPrimitivePseudoActualRim
namespace GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
variable (O:Outer M){K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (r R:Fin p→ℝ)(hr:∀i,0<r i∧r i<R i)(hR:∀i,R i<L.k (some i))
variable (hK:∀i:ZMod p,M.K i=K (phase i))
variable (hB:∀i:ZMod p,M.B i=fill (K:=K) (P:=P) (phase i) (r (phase i)))
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (phase i):ℂ)*I)) '' Icc 0 1)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "big"=>fun i:ZMod p=>large (τ:=τ) O (K:=K) (P:=P) i (R (phase i))
local notation "t₀"=>fun i:ZMod p=>r (phase i)
local notation "R₀"=>fun i:ZMod p=>R (phase i)
local notation "small"=>C (τ:=τ) O

include hR in
lemma strip_hi (i:ZMod p):R₀ i≤h (some (phase i)):=
  (((hR _).le.trans (L.half _))).trans (half_le_self (H.pos _).le)

include hR hK in
theorem physical_collar_regular (i:ZMod p)(z:Strip (R₀ i)):P (some (phase i)) z.val∈X₀:=by
  have hMap: P (some (phase i)) z.val∈physicalDomain O.U K:=
    (H.af _).maps (S_mono (strip_hi O H L R hR i) z.property)
  exact ⟨hMap.1,fun he=>hMap.2 (actual_all_finite_punctures_in_cores (M:=M) (τ:=τ) hK he)⟩

def pr (i:ZMod p):C(Strip (R₀ i),X₀):=
  ⟨fun z=>⟨P (some (phase i)) z.val,physical_collar_regular O H L R hR hK i z⟩,
    (continuousOn_iff_continuous_domRestrict.1 ((H.af _).diff.continuousOn.mono (S_mono (strip_hi O H L R hR i)))).subtype_mk _⟩

theorem pr_open (i:ZMod p):IsOpenMap (pr (τ:=τ) O H L R hR hK i):=by
  intro W hW
  let V:Set ℂ:=Subtype.val '' W
  have hVo:IsOpen V:=(isOpen_S _).isOpenMap_subtype_val _ hW
  have hv:V⊆S (h (some (phase i))):=
    (image_subset_iff.2 (fun z hz=>S_mono (strip_hi O H L R hR i) z.property))
  have he:pr (τ:=τ) O H L R hR hK i '' W=Subtype.val ⁻¹' (P (some (phase i)) '' V):=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨v.val,⟨v,hv,rfl⟩,rfl⟩
    · rintro ⟨v,⟨u,hu,rfl⟩,he⟩;exact ⟨u,hu,Subtype.ext he⟩
  rw[he]
  exact (image_open (H.af _) hVo hv).preimage continuous_subtype_val

theorem pr_period (i:ZMod p)(n:ℤ)(z:Strip (R₀ i)):
    pr (τ:=τ) O H L R hR hK i (shift n z)=pr (τ:=τ) O H L R hR hK i z:=
  Subtype.ext ((H.af _).per (S_mono (strip_hi O H L R hR i) z.property) n)
theorem pr_exact (i:ZMod p)(v z:Strip (R₀ i))(he:pr (τ:=τ) O H L R hR hK i v=pr (τ:=τ) O H L R hR hK i z):
    ∃n:ℤ,z=shift n v:=by
  obtain ⟨n,hn⟩:=L.fibers (some (phase i)) v.val (S_mono (hR _).le v.property)
      z.val (S_mono (hR _).le z.property) (congrArg Subtype.val he)
  exact ⟨n,Subtype.ext hn⟩
theorem pr_inside (i:ZMod p):range (pr (τ:=τ) O H L R hR hK i)⊆big i:=by
  rintro _ ⟨z,rfl⟩
  exact Or.inr ⟨z.val,z.property,rfl⟩

include hr hB in
theorem collar_fine_iff (i:ZMod p)(z:Strip (R₀ i)):
    pr (τ:=τ) O H L R hR hK i z∈small i↔z.val.im<t₀ i:=by
  change P (some (phase i)) z.val∈M.B i↔_
  rw[hB]
  constructor
  · rintro (hK'|⟨v,hv,he⟩)
    · exact False.elim (((H.af _).maps (S_mono (strip_hi O H L R hR i) z.property)).2 (mem_iUnion.2 ⟨phase i,hK'⟩))
    · have hL:v∈S (L.k (some (phase i))):=S_mono ((hr _).2.le.trans (hR _).le) hv
      obtain ⟨n,hn⟩:=L.fibers _ v hL z.val (S_mono (hR _).le z.property) he
      have hIm:z.val.im=v.im:=by simpa using congrArg Complex.im hn
      exact hIm ▸ hv.2
  · intro hz
    exact Or.inr ⟨z.val,⟨z.property.1,hz⟩,rfl⟩

include hFr hr in
theorem actual_collar_boundary (i:ZMod p)(x:X₀):
    x∈closure (small i)\small i↔∃s:ℝ,x=pr (τ:=τ) O H L R hR hK i (linePoint (hr (phase i)).1 (hr (phase i)).2 s):=by
  have hX:=targetOpen (τ:=τ) O
  have hFront:x∈closure (small i)\small i↔(x:ℂ)∈frontier (M.B i):=by
    change x∈closure (Subtype.val ⁻¹' M.B i)\Subtype.val ⁻¹' M.B i↔_
    rw[←hX.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val,
      frontier,(M.Bopen i).interior_eq]
    rfl
  rw[hFront,hFr]
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨s,Subtype.ext ?_⟩
    change (x:ℂ)=P (some (phase i)) ⟨s,t₀ i⟩
    rw[←he]
    apply congrArg (P (some (phase i)))
    apply Complex.ext <;> simp
  · rintro ⟨s,hs⟩
    let j:ℤ:=⌊s⌋
    let a:ℝ:=s-(j:ℝ)
    have ha:a∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨a,ha,?_⟩
    let z:Strip (R₀ i):=linePoint (hr (phase i)).1 (hr (phase i)).2 a
    have he:shift j z=linePoint (hr (phase i)).1 (hr (phase i)).2 s:=by
      apply Subtype.ext
      apply Complex.ext
      · simp[shift,z,linePoint,a]
      · simp[shift,z,linePoint]
    have hPr:=pr_period (τ:=τ) O H L R hR hK i j z
    rw[he] at hPr
    rw[hs,hPr]
    change P (some (phase i)) ((a:ℂ)+(t₀ i:ℂ)*I)=P (some (phase i)) ⟨a,t₀ i⟩
    apply congrArg (P (some (phase i)))
    apply Complex.ext <;> simp

/-- The actual literal collar atlas. Its thickness is derived by
taking half the smaller true physical height margin. -/
def atlas:Atlas (small) (big) where
  R:=R₀
  t:=t₀
  δ i:=min (t₀ i) (R₀ i-t₀ i)/2
  tp i:=(hr _).1
  tr i:=(hr _).2
  dp i:=half_pos (lt_min (hr _).1 (sub_pos.2 (hr _).2))
  dt i:=(half_lt_self (lt_min (hr _).1 (sub_pos.2 (hr _).2))).trans_le (min_le_left _ _)
  dr i:=by
    have h: min (t₀ i) (R₀ i-t₀ i)/2<R₀ i-t₀ i:=
      (half_lt_self (lt_min (hr _).1 (sub_pos.2 (hr _).2))).trans_le (min_le_right _ _)
    linarith
  pr:=pr (τ:=τ) O H L R hR hK
  opened:=pr_open (τ:=τ) O H L R hR hK
  period:=pr_period (τ:=τ) O H L R hR hK
  exactFiber:=pr_exact (τ:=τ) O H L R hR hK
  inside:=pr_inside (τ:=τ) O H L R hR hK
  fine:=collar_fine_iff (τ:=τ) O H L r R hr hR hK hB
  boundary:=actual_collar_boundary (τ:=τ) O H L r R hr hR hK hFr
end GeneralMultibrot.ActualPrimitivePseudoActualTargetAtlas
