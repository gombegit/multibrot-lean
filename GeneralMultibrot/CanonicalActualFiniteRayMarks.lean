/-
Private general-degree Multibrot. The true finite actual global
landed-ray bouquet at specified physical cusp vertices determines
a genuine finite set of ordinary circular marks, with no increase
in cardinality. Normalize its unique real lifts in [0,1), sort
and append a turn. The complete mark-free real side intervals and
all integer translates are then exactly recovered from the actual
physical ray mark set, not a symbolic finite labeling.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport
public import GeneralMultibrot.CanonicalArbitraryCuspAccessCount
public import GeneralMultibrot.CanonicalActualRadialSides
public import GeneralMultibrot.CanonicalAnnularCutPartition

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
set_option maxHeartbeats 2200000

/-- Exact set of true landed global rays at designated vertices. -/
def actualRayLandingPairs {d : ℕ} (hd : 2≤d) (c : ℂ) (M : Set ℂ) : Set (ℂ × ℂ) :=
  {v|‖v.1‖=1∧v.2∈M∧Tendsto
    (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c v.1) (𝓝[>] 0) (𝓝 v.2)}

/-- True finite physical ray-pair set from finite marked vertices
and a finite actual landing portrait at every marked vertex. -/
theorem actual_ray_landing_pairs_finite {d : ℕ} (hd : 2≤d) {c : ℂ} {M : Set ℂ}
    (hM : M.Finite)
    (hRay : ∀ p∈M,{u:ℂ|‖u‖=1∧Tendsto
      (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c u) (𝓝[>] 0) (𝓝 p)}.Finite) :
    (actualRayLandingPairs hd c M).Finite := by
  letI : Finite M := hM
  have hFinite : (⋃ p:M, ({u:ℂ|‖u‖=1∧Tendsto
        (rayPt (fun (q : ℂ × ℂ) => globalChi d hd q.1 q.2) c u) (𝓝[>] 0) (𝓝 (p:ℂ))} ×ˢ {(p:ℂ)})).Finite :=
    finite_iUnion fun p=>(hRay p p.2).prod (finite_singleton _)
  apply hFinite.subset
  rintro v ⟨hv,hp,hL⟩
  exact mem_iUnion.mpr ⟨⟨v.2,hp⟩,⟨⟨hv,hL⟩,rfl⟩⟩

/-- The exact ordinary circular mark set of the real physical
landing pairs is finite, nonempty, and has cardinality at most the
actual number of rays, by true ordinary direction existence and
uniqueness at each actual ray. -/
theorem actual_finite_ordinary_ray_mark_circle {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {K M : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    (hMK : M⊆K) (R : ReflectedOrdinaryEnd θ P h)
    (hL : (actualRayLandingPairs hd c M).Finite)
    (hLn : (actualRayLandingPairs hd c M).Nonempty) :
    ∃ C : Set ℂ,C.Finite∧C.Nonempty∧(∀ q∈C,‖q‖=1)∧
      C.ncard≤(actualRayLandingPairs hd c M).ncard∧
      ∀ x :ℝ,x∈actualRealRayMarks hd c M R↔R.axisPhase x∈C := by
  classical
  let L := actualRayLandingPairs hd c M
  letI : Finite L := hL
  have hQ (u : L) : ∃ q : ℂ,‖q‖=1∧Tendsto (θ∘
      rayPt (fun (v : ℂ × ℂ) => globalChi d hd v.1 v.2) c u.1.1) (𝓝[>] 0) (𝓝 q) :=
    actual_global_landed_ray_ordinary_phase hd hc E hK hKF u.2.1 (hMK u.2.2.1) u.2.2.2
  choose q hq hqL using hQ
  let C := range q
  have hCn : C.Nonempty := by
    obtain ⟨u,hu⟩ := hLn
    exact ⟨q ⟨u,hu⟩,mem_range_self _⟩
  have hCard : C.ncard≤L.ncard := by
    have e := Set.ncard_image_le (f:=q) (s:=univ) (finite_univ (α:=L))
    rwa [image_univ,ncard_coe L] at e
  refine ⟨C,finite_range q,hCn,?_,hCard,?_⟩
  · rintro w ⟨u,rfl⟩;exact hq u
  · intro x
    constructor
    · rintro ⟨u,p,hu,hp,hLand,hPhase⟩
      let i : L := ⟨(u,p),hu,hp,hLand⟩
      exact ⟨i,tendsto_nhds_unique (hqL i) hPhase⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.1.1,i.1.2,i.2.1,i.2.2.1,i.2.2.2,hi ▸ hqL i⟩

/-- Exact real finite ordinary mark order for a complete finite
unit phase set. The increasing list represents EVERY actual ray
mark and every integer translate. Every actual ray-free real
coordinate lies between two of these consecutive marks. -/
theorem actual_sorted_real_marks {d : ℕ} (hd : 2≤d) {c : ℂ} {M : Set ℂ}
    {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h)
    {C : Set ℂ} (hC : C.Finite) (hCn : C.Nonempty)
    (hCN : ∀ q∈C,‖q‖=1)
    (hMark : ∀ x :ℝ,x∈actualRealRayMarks hd c M R↔R.axisPhase x∈C) :
    ∃ m : ℕ,m=C.ncard∧0<m∧∃ r : ℕ→ℝ,
      (∀ i<m,r i<r (i+1))∧r m=r 0+1∧
      (∀ x : ℝ,x∈actualRealRayMarks hd c M R↔∃ i:Fin m,∃ n:ℤ,x=r i+n)∧
      (∀ x : ℝ,x∉actualRealRayMarks hd c M R→∃ i:Fin m,∃ n:ℤ,x∈Ioo (r i+n) (r (i+1)+n)) := by
  classical
  letI : Finite C := hC
  letI : Nonempty C := hCn.coe_sort
  let m := Nat.card C
  have hm : 0<m := Nat.card_pos
  let e : Fin m≃C := (Nat.equivFinOfCardPos hm.ne').symm
  have hChoose (i : Fin m) : ∃ v : ℝ,v∈Ico (0:ℝ) 1∧R.axisPhase v=(e i:ℂ) := by
    obtain ⟨z,hz⟩ := R.axisPhase_onto_sphere (hCN _ (e i).2)
    obtain ⟨n,hn,hn'⟩ := shifted_fundamental 0 z
    let v := z-(n:ℝ)
    have hv : v∈Ico (0:ℝ) 1 := ⟨by dsimp [v];linarith,by dsimp [v];push_cast at hn';linarith⟩
    have he := R.axisPhase_period v n
    rw [show v+(n:ℝ)=z by dsimp [v];ring,hz] at he
    exact ⟨v,hv,he.symm⟩
  choose v hv hvP using hChoose
  have hvI : Injective v := fun i j h=>e.injective (Subtype.ext (by rw [←hvP i,←hvP j,h]))
  obtain ⟨σ,hσI,r,hr,hlt,hper⟩ := normalized_finite_phase_order hm hvI (fun i=>(hv i).1) (fun i=>(hv i).2)
  have hσS : Surjective σ := Finite.surjective_of_injective hσI
  have hrC (i : Fin m) : R.axisPhase (r i)∈C := by rw [hr,hvP];exact (e (σ i)).2
  have hrEq : ∀ x:ℝ,x∈actualRealRayMarks hd c M R↔∃ i:Fin m,∃ n:ℤ,x=r i+n := by
    intro x;rw [hMark]
    constructor
    · intro hx
      let j := e.symm ⟨R.axisPhase x,hx⟩
      obtain ⟨i,hi⟩ := hσS j
      have he : R.axisPhase (r i)=R.axisPhase x := by rw [hr,hvP,hi];simp [j]
      obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp he
      exact ⟨i,n,hn⟩
    · rintro ⟨i,n,rfl⟩
      rw [R.axisPhase_period]
      exact hrC i
  refine ⟨m,by rw [←Set.ncard_coe C,ncard_univ],hm,r,hlt,hper,hrEq,?_⟩
  intro x hx
  obtain ⟨n,hn,hn'⟩ := shifted_fundamental (r 0) x
  let z := x-(n:ℝ)
  have hz : z∈Ico (r 0) (r 0+1) := ⟨by dsimp [z];linarith,by dsimp [z];push_cast at hn';linarith⟩
  have hCut (i : ℕ) (hi : i<m) : z≠r i := by
    intro he
    exact hx ((hrEq x).mpr ⟨⟨i,hi⟩,n,by dsimp [z] at he;linarith⟩)
  obtain ⟨i,hi⟩ := sorted_phase_interval hm r hlt hper hz hCut
  exact ⟨i,n,⟨by dsimp [z] at hi;linarith [hi.1],by dsimp [z] at hi;linarith [hi.2]⟩⟩

/-- Direct increasing-coordinate ordinary side partition, made
from a genuine sorted mark list. Same lifted side implies exact
same endpoints, all integer translates included. -/
noncomputable def actualIncreasingSidePartition {ι : Type*} (m : ι→ℕ)
    (r : ι→ℕ→ℝ) (hr : ∀ e i,i<m e → r e i<r e (i+1))
    (hm : ∀ e,r e (m e)=r e 0+1) : MarkedSidePartition ι where
  Side e := Fin (m e)
  lo e i := r e i
  hi e i := r e (i+1)
  pos e i := hr e i i.isLt
  overlap e i j n p he := by
    obtain ⟨x,hx,hy⟩ := he
    have hNeg : ((Ioo (-(r e (i+1))+(-n:ℤ)) (-r e i+(-n:ℤ)))∩
        (Ioo (-(r e (j+1))+(-p:ℤ)) (-r e j+(-p:ℤ)))).Nonempty := by
      refine ⟨-x,⟨by push_cast;linarith [hx.2],by push_cast;linarith [hx.1]⟩,
        ⟨by push_cast;linarith [hy.2],by push_cast;linarith [hy.1]⟩⟩
    obtain ⟨h1,h2⟩ := actual_radial_overlap (hr e) (hm e) i j (-n) (-p) hNeg
    push_cast at h1 h2
    exact ⟨by linarith,by linarith⟩

end GeneralMultibrot.CanonicalFullContinuum
