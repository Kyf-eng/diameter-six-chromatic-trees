import DiameterSix.ProperTrees
import DiameterSix.StarSpin
import DiameterSix.LevelsSteiner
import Mathlib.Data.Matrix.Notation
import Mathlib.RingTheory.Localization.FractionRing

/-! Specializing the ordinary spin observable to the trivariate
independent-set polynomial when every core vertex has a pendant leaf. -/

noncomputable section

open Classical Finset DiameterSix.Graph DiameterSix.Assembly DiameterSix.Factorization

namespace DiameterSix.ProperSpin

variable {F K A B C : Type*} [Fintype K] [CommRing F]

private def lastActivity (a b : K → F) (n : ℕ) (k : K) : F :=
  a k * branchResponse a b k ^ n

private def branchActivity (a b : K → F) (m : Multiset ℕ) (k : K) : F :=
  a k * (m.map (fun n => branchResponse (lastActivity a b n) b k)).prod

private def signatureSpin (a b : K → F) (m : Multiset (Multiset ℕ)) : F :=
  ∑ k, a k * (m.map fun h => branchResponse (branchActivity a b h) b k).prod

variable [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] in
private theorem branch_product (s : Levels A B C) (v : A) (f : ℕ → F) :
    (∏ j ∈ univ.filter (fun j => s.parent₂ j = v), f (s.terminalCount j)) =
    ((s.branch v).map f).prod := by
  classical
  change _ = (((univ : Finset {j // s.parent₂ j = v}).val.map
    (fun j => s.terminalCount j.val)).map f).prod
  rw [Multiset.map_map]
  exact prod_subtype _ (fun _ => by simp) _

private theorem shell_formula (s : Levels A B C) (a b : K → F) :
    shellSpinProduct s a b = signatureSpin a b s.signature := by
  classical
  let inner := absorbedActivity (fun j : C => (Sum.inr (s.parent₃ j) : (Unit ⊕ A) ⊕ B))
    (fun _ => a) b
  have l₁ (j : Unit ⊕ A) : inner (.inl j) = a := by
    funext k
    simp [inner, absorbedActivity]
  have l₂ (j : B) : inner (.inr j) = lastActivity a b (s.terminalCount j) := by
    funext k
    simp [inner, absorbedActivity, lastActivity, Levels.terminalCount, Fintype.card_subtype]
  let hubs := absorbedActivity (fun j : B => (Sum.inr (s.parent₂ j) : Unit ⊕ A)) inner b
  have h₁ : hubs (.inl ()) = a := by
    funext k
    simp [hubs,absorbedActivity,l₁]
  have h₂ (j : A) : hubs (.inr j) = branchActivity a b (s.branch j) := by
    funext k
    simp only [hubs,absorbedActivity,l₁,l₂,Sum.inr.injEq,branchActivity]
    exact congrArg (a k * ·) (branch_product s j (fun n => branchResponse (lastActivity a b n) b k))
  change (∑ k, hubs (.inl ()) k * ∏ j : A, branchResponse (hubs (.inr j)) b k) = _
  simp only [h₁,h₂,signatureSpin,Levels.signature]
  apply sum_congr rfl
  intro k _
  congr 1
  change _ = (((univ : Finset A).val.map s.branch).map _).prod
  rw [Multiset.map_map]
  rfl

/-- The deep count in the parameterization equals the number of actual
level-one ancestors of level-three vertices. -/
theorem deepCount_eq (s : Levels A B C) : Proper.deepCount s.signature = (LevelsSteiner.deep s).card := by
  classical
  have hb (a : A) :
      (s.branch a).filter (· ≠ 0) ≠ 0 ↔ ∃ c : C, s.parent₂ (s.parent₃ c) = a := by
    constructor
    · intro h
      obtain ⟨n,hn⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr h)
      obtain ⟨hn,hp⟩ := Multiset.mem_filter.mp hn
      change n ∈ (univ : Finset {b // s.parent₂ b = a}).val.map (fun b => s.terminalCount b.val) at hn
      obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hn
      have hh : Nonempty {c // s.parent₃ c = b.val} := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
      obtain ⟨c,hc⟩ := hh
      exact ⟨c, hc ▸ b.property⟩
    · rintro ⟨c,hc⟩ hzero
      let b : {b // s.parent₂ b = a} := ⟨s.parent₃ c,hc⟩
      have hm : s.terminalCount b.val ∈ s.branch a := Multiset.mem_map.mpr ⟨b,by simp,rfl⟩
      have hp : 0<s.terminalCount b.val := Fintype.card_pos_iff.mpr ⟨⟨c,rfl⟩⟩
      have : s.terminalCount b.val ∈ (s.branch a).filter (· ≠ 0) :=
        Multiset.mem_filter.mpr ⟨hm,hp.ne'⟩
      rw [hzero] at this
      simp at this
  rw [Proper.deepCount_eq_filter]
  change (((univ : Finset A).val.map s.branch).filter _).card = _
  rw [Multiset.filter_map,Multiset.card_map]
  change (univ.filter (fun a => (s.branch a).filter (· ≠ 0) ≠ 0)).card = _
  congr 1
  ext a
  simp [LevelsSteiner.deep,hb]

section Specialization

variable {E : Type*} [Field E]

structure Point (E : Type*) where
  t : E
  x : E
  y : E
  D : E
  third : E
  increment : E

private def Point.a (v : Point E) : Fin 3 → E :=
  ![v.t*v.D*v.x, v.D*v.y, v.third]

private def Point.b (v : Point E) : Fin 3 → E :=
  ![-1,v.y⁻¹-1,v.increment]

private def Point.spectral (v : Point E) : Prop :=
  (fun k => branchResponse v.a v.b k) = ![v.x,1,0]

private theorem resp_red (v : Point E) (f : Fin 3 → E) :
    branchResponse f v.b 0 = f 1 + f 2 := by
  simp [branchResponse, Point.b, Fin.sum_univ_three]
  ring

private theorem resp_blue (v : Point E) (f : Fin 3 → E) :
    branchResponse f v.b 1 = f 0 + f 1*v.y⁻¹ + f 2 := by
  simp [branchResponse, Point.b, Fin.sum_univ_three]
  ring

private def coreAct (v : Point E) (q : ℕ) : Fin 3 → E :=
  ![v.D*(v.t*v.x^q),v.D*v.y,0]

private theorem last_pos (v : Point E) (hv : v.spectral) (q : ℕ) (hq : 1 < q) :
    lastActivity v.a v.b (q-1) = coreAct v q := by
  have hx : v.x^(q-1)*v.x = v.x^q := by rw [←pow_succ]; congr 1; omega
  have hn : q-1 ≠ 0 := by omega
  funext k
  have he := congrFun hv k
  simp only [lastActivity, he]
  fin_cases k <;> simp [Point.a, coreAct, hn]
  linear_combination (v.t*v.D) * hx

private theorem last_zero (a b : Fin 3 → E) : lastActivity a b 0 = a := by
  funext k
  simp [lastActivity]

private theorem shallow (v : Point E) (n : ℕ) :
    branchActivity v.a v.b (Multiset.replicate n 0) = lastActivity v.a v.b n := by
  funext k
  simp [branchActivity, lastActivity, last_zero]

private def factor (v : Point E) (q : ℕ) := 1+v.t*v.x^q
private def pool (v : Point E) (m : Multiset ℕ) := (m.map (factor v)).prod

private theorem term_red (v : Point E) (q : ℕ) :
    branchResponse (coreAct v q) v.b 0 = v.D*v.y := by
  simp [resp_red,coreAct]

private theorem term_blue (v : Point E) (hy : v.y ≠ 0) (q : ℕ) :
    branchResponse (coreAct v q) v.b 1 = v.D * factor v q := by
  simp [resp_blue,coreAct,factor,mul_assoc,hy]
  ring

private theorem prodScale {α : Type*} (m : Multiset α) (n : α → ℕ) (D : E) (f : α → E) :
    (m.map (fun a => D^n a * f a)).prod =
      D^(m.map n).sum * (m.map f).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih,pow_add]; ring

private theorem prodConstScale {α : Type*} (m : Multiset α) (D : E) (f : α → E) :
    (m.map (fun a => D * f a)).prod =
      D^m.card * (m.map f).prod := by
  simp [Multiset.prod_map_mul]

private theorem branch_split (v : Point E) (w : WingData) (k : Fin 3) :
    branchActivity v.a v.b (Proper.wingBranch w) k =
      lastActivity v.a v.b (w.weight-1) k *
      (w.clusterOrders.map (fun q => branchResponse (lastActivity v.a v.b (q-1)) v.b k)).prod := by
  simp [branchActivity, Proper.wingBranch, Multiset.map_map, Function.comp_def, last_zero,
    lastActivity, mul_assoc]

private def properWing (w : WingData) : Prop :=
  1 < w.weight ∧ ∀ q ∈ w.clusterOrders, 1 < q

/-- Every center, wing root, and terminal of the core has an original leaf. -/
def allLeafy (s : Proper.Data) : Prop :=
  1 < s.centerWeight ∧ (∀ q ∈ s.centerPool, 1 < q) ∧ ∀ w ∈ s.wings, properWing w

private theorem wing_activity (v : Point E) (hv : v.spectral) (hy : v.y ≠ 0) (w : WingData)
    (hw : properWing w) : branchActivity v.a v.b (Proper.wingBranch w) =
    ![v.D^(w.clusterOrders.card+1) * (v.t*v.x^w.weight*v.y^w.clusterOrders.card),
      v.D^(w.clusterOrders.card+1) * (v.y*pool v w.clusterOrders),0] := by
  funext k
  rw [branch_split, last_pos v hv w.weight hw.1]
  have hh : (w.clusterOrders.map (fun q => branchResponse (lastActivity v.a v.b (q-1)) v.b k)) =
      w.clusterOrders.map (fun q => branchResponse (coreAct v q) v.b k) :=
    Multiset.map_congr rfl fun q hq => by rw [last_pos v hv q (hw.2 q hq)]
  rw [hh]
  fin_cases k
  · simp only [term_red]
    simp [coreAct,resp_red,mul_pow,pow_succ]
    ring
  · change coreAct v w.weight 1 *
      (w.clusterOrders.map (fun q => branchResponse (coreAct v q) v.b 1)).prod = _
    simp only [term_blue v hy]
    rw [prodConstScale]
    simp [coreAct,pool,pow_succ]
    ring
  · simp [coreAct]

private theorem wing_red (v : Point E) (hv : v.spectral) (hy : v.y ≠ 0)
    (w : WingData) (hw : properWing w) :
    branchResponse (branchActivity v.a v.b (Proper.wingBranch w)) v.b 0 =
    v.D^(w.clusterOrders.card+1) * (v.y*pool v w.clusterOrders) := by
  simp [resp_red,wing_activity v hv hy w hw]

private theorem wing_blue (v : Point E) (hv : v.spectral) (hy : v.y ≠ 0)
    (w : WingData) (hw : properWing w) :
    branchResponse (branchActivity v.a v.b (Proper.wingBranch w)) v.b 1 =
    v.D^(w.clusterOrders.card+1) * (pool v w.clusterOrders + v.t*v.x^w.weight*v.y^w.clusterOrders.card) := by
  simp [resp_blue,wing_activity v hv hy w hw]
  field_simp
  ring

private theorem emptyBranch (v : Point E) : branchActivity v.a v.b 0 = v.a := by
  funext k
  simp [branchActivity]

private theorem center_split (v : Point E) (p : Proper.Data) (k : Fin 3) :
    v.a k * (p.shellSignature.map fun h => branchResponse (branchActivity v.a v.b h) v.b k).prod =
    lastActivity v.a v.b (p.centerWeight-1) k *
      (p.centerPool.map (fun q => branchResponse (lastActivity v.a v.b (q-1)) v.b k)).prod *
      (p.wings.map (fun w => branchResponse (branchActivity v.a v.b (Proper.wingBranch w)) v.b k)).prod := by
  simp [Proper.Data.shellSignature, Multiset.map_map, Function.comp_def, emptyBranch,shallow,
    lastActivity,mul_assoc]

/-- The number of original nonleaves, expressed in parameters read on the three shells. -/
def coreSize (p : Proper.Data) : ℕ :=
  p.centerPool.card + (p.wings.map (fun w => w.clusterOrders.card+1)).sum + 1

private theorem signature_specialization (v : Point E) (hv : v.spectral) (hy : v.y ≠ 0)
    (p : Proper.Data) (hp : allLeafy p) :
    signatureSpin v.a v.b p.shellSignature = v.y*v.D^(coreSize p)*p.independentAt v.t v.x v.y := by
  have hc (k : Fin 3) : (p.centerPool.map (fun q => branchResponse (lastActivity v.a v.b (q-1)) v.b k)) =
      p.centerPool.map (fun q => branchResponse (coreAct v q) v.b k) :=
    Multiset.map_congr rfl fun q hq => by rw [last_pos v hv q (hp.2.1 q hq)]
  have wr : (p.wings.map (fun w => branchResponse (branchActivity v.a v.b (Proper.wingBranch w)) v.b 0)) =
      p.wings.map (fun w => v.D^(w.clusterOrders.card+1)*(v.y*pool v w.clusterOrders)) :=
    Multiset.map_congr rfl fun w hw => wing_red v hv hy w (hp.2.2 w hw)
  have wb : (p.wings.map (fun w => branchResponse (branchActivity v.a v.b (Proper.wingBranch w)) v.b 1)) =
      p.wings.map (fun w => v.D^(w.clusterOrders.card+1)*(pool v w.clusterOrders + v.t*v.x^w.weight*v.y^w.clusterOrders.card)) :=
    Multiset.map_congr rfl fun w hw => wing_blue v hv hy w (hp.2.2 w hw)
  have hpool : pool v p.wingPool = (p.wings.map (fun w => pool v w.clusterOrders)).prod := by
    simp [pool, Proper.Data.wingPool, Multiset.map_bind, Multiset.prod_bind]
  have hpow : v.y^p.centerPool.card * v.y^p.wings.card = v.y*v.y^p.centerDegree := by
    rw [←pow_add, ←pow_succ']
    congr 1
    dsimp [Proper.Data.centerDegree]
    have := p.many
    omega
  have hi : p.independentAt v.t v.x v.y =
      pool v p.centerPool * (p.wings.map (fun w => pool v w.clusterOrders + v.t*v.x^w.weight*v.y^w.clusterOrders.card)).prod +
      v.t*v.x^p.centerWeight*v.y^p.centerDegree*pool v p.wingPool := rfl
  rw [signatureSpin,Fin.sum_univ_three]
  simp only [center_split, last_pos v hv p.centerWeight hp.1, hc, wr, wb]
  simp only [term_red, term_blue v hy]
  simp only [show coreAct v p.centerWeight 0 = v.D*(v.t*v.x^p.centerWeight) from rfl,
    show coreAct v p.centerWeight 1 = v.D*v.y from rfl,
    show coreAct v p.centerWeight 2 = 0 from rfl, zero_mul, add_zero]
  rw [hi, hpool]
  rw [prodScale p.wings (fun w => w.clusterOrders.card+1) v.D (fun w => v.y*pool v w.clusterOrders),
    prodScale p.wings (fun w => w.clusterOrders.card+1) v.D
      (fun w => pool v w.clusterOrders + v.t*v.x^w.weight*v.y^w.clusterOrders.card)]
  simp only [prodConstScale,Multiset.map_const',Multiset.prod_replicate,coreSize,pow_succ,pow_add,mul_pow]
  rw [show (p.centerPool.map (factor v)).prod = pool v p.centerPool from rfl]
  change _ = v.y * (v.D^p.centerPool.card * v.D^(p.wings.map (fun w => w.clusterOrders.card+1)).sum * v.D) * _
  linear_combination v.D^(p.wings.map (fun w => w.clusterOrders.card+1)).sum *
    v.D^p.centerPool.card * v.D * v.t*v.x^p.centerWeight *
    (p.wings.map (fun w => pool v w.clusterOrders)).prod * hpow

private def prescribed (t x y : E) : Point E :=
  let D := (1-x)/(1+t*x-y)
  let c := 1-(1+t*x)*D
  ⟨t,x,y,D,c,-(1+(y-1)*D)/c⟩

private theorem prescribed_spectral (t x y : E) (hy : y ≠ 0)
    (hd : 1+t*x-y ≠ 0) (hc : x+t*x^2-y ≠ 0) : (prescribed t x y).spectral := by
  let D := (1-x)/(1+t*x-y)
  let c := 1-(1+t*x)*D
  have he : D*(1+t*x-y) = 1-x := div_mul_cancel₀ _ hd
  have hprod : c*(1+t*x-y) = x+t*x^2-y := by
    dsimp [c]
    linear_combination -(1+t*x)*he
  have cn : c ≠ 0 := fun h => hc (by simpa [h] using hprod.symm)
  funext k
  fin_cases k
  · change branchResponse _ _ (0 : Fin 3) = x
    rw [resp_red]
    change D*y + c = x
    dsimp [c]
    linear_combination -he
  · change branchResponse _ _ (1 : Fin 3) = 1
    rw [resp_blue]
    change t*D*x+(D*y)*y⁻¹+c=1
    dsimp [c]
    field_simp
    ring
  · change branchResponse _ _ (2 : Fin 3) = 0
    rw [branchResponse,Fin.sum_univ_three]
    change t*D*x+D*y+c+c*(-(1+(y-1)*D)/c)=0
    field_simp [cn]
    dsimp [c]
    ring

private def counterPoint : Point ℚ := ⟨0,0,1/2,2,-1,0⟩

private theorem counter_spectral : counterPoint.spectral := by
  funext k
  fin_cases k <;> norm_num [counterPoint,branchResponse,Point.a,Point.b,Fin.sum_univ_three]
  all_goals change 1+(-1:ℚ)=0; norm_num

private theorem t_zero (p : Proper.Data) (x y : E) : p.independentAt 0 x y = 1 := by
  let v : Point E := ⟨0,x,y,1,0,0⟩
  change pool v p.centerPool * (p.wings.map (fun w => pool v w.clusterOrders +
      0*x^w.weight*y^w.clusterOrders.card)).prod + 0*x^p.centerWeight*y^p.centerDegree*pool v p.wingPool = _
  simp [pool,factor,v]

private abbrev QPoly := MvPolynomial (Fin 3) ℚ
private abbrev EFrac := FractionRing QPoly

private def variableAt (i : Fin 3) : EFrac := algebraMap QPoly EFrac (MvPolynomial.X i)

private theorem nonzeroAt (p : QPoly) (values : Fin 3 → ℚ) (h : MvPolynomial.eval values p ≠ 0) :
    algebraMap QPoly EFrac p ≠ 0 := by
  intro hz
  have hp : p = 0 := IsFractionRing.injective QPoly EFrac (hz.trans (map_zero _).symm)
  exact h (by simp [hp])

private def generic : Point EFrac := prescribed (variableAt 0) (variableAt 1) (variableAt 2)

private theorem generic_regular : generic.spectral ∧ generic.y ≠ 0 ∧ generic.D ≠ 0 := by
  let f : QPoly →+* EFrac := algebraMap QPoly EFrac
  have hy : variableAt 2 ≠ 0 := nonzeroAt _ (fun _ => 1) (by simp)
  have hx : 1-variableAt 1 ≠ 0 := by
    have he : f (1-MvPolynomial.X 1) = 1-variableAt 1 := by rw [map_sub, map_one]; rfl
    rw [←he]
    exact nonzeroAt _ (fun _ => 0) (by simp)
  have hd : 1+variableAt 0*variableAt 1-variableAt 2 ≠ 0 := by
    have he : f (1+MvPolynomial.X 0*MvPolynomial.X 1-MvPolynomial.X 2) =
        1+variableAt 0*variableAt 1-variableAt 2 := by rw [map_sub,map_add,map_mul,map_one]; rfl
    rw [←he]
    exact nonzeroAt _ (fun _ => 0) (by simp)
  have hc : variableAt 1+variableAt 0*(variableAt 1)^2-variableAt 2 ≠ 0 := by
    have he : f (MvPolynomial.X 1+MvPolynomial.X 0*(MvPolynomial.X 1)^2-MvPolynomial.X 2) =
        variableAt 1+variableAt 0*(variableAt 1)^2-variableAt 2 := by
      rw [map_sub,map_add,map_mul,map_pow]; rfl
    rw [←he]
    exact nonzeroAt _ ![0,0,1] (by simp)
  exact ⟨prescribed_spectral _ _ _ hy hd hc, hy, div_ne_zero hx hd⟩

private def embed : MvPolynomial (Fin 3) ℕ →+* EFrac :=
  (algebraMap QPoly EFrac).comp (MvPolynomial.map (Nat.castRingHom ℚ))

private theorem generic_eval (p : Proper.Data) :
    p.independentAt generic.t generic.x generic.y = embed p.independentPolynomial := by
  rw [Proper.Data.independentPolynomial,Proper.map_independentAt]
  congr 1 <;> simp [generic,prescribed,embed,variableAt]

private theorem embed_injective : Function.Injective embed :=
  (IsFractionRing.injective QPoly EFrac).comp (MvPolynomial.map_injective _ Nat.cast_injective)

end Specialization

section Observed

variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [Fintype G.edgeSet] [Fintype H.edgeSet]
variable (g : G.IsTree) (h : H.IsTree) (u : V) (v : W)
variable (hu : ∀ x, G.dist x u ≤ 3) (hv : ∀ x, H.dist x v ≤ 3)
variable (hs : 2 ≤ Proper.deepCount (levelsOfTree G g.isConnected u).signature)
variable (ht : 2 ≤ Proper.deepCount (levelsOfTree H h.isConnected v).signature)

include hu hv in
/-- The ordinary coloring invariant of the original trees determines the
actual multivariate independent polynomial on their proper cores.  A rational
specialization first reads the normalization exponent; the generic one embeds
all three independent variables into the rational function field. -/
theorem independentPolynomial_of_ordinaryCSFEq
    (ls : allLeafy (Proper.ofShellSignature _ hs)) (lt : allLeafy (Proper.ofShellSignature _ ht))
    (he : OrdinaryCSFEq G H) :
    (Proper.ofShellSignature _ hs).independentPolynomial =
      (Proper.ofShellSignature _ ht).independentPolynomial := by
  let s := levelsOfTree G g.isConnected u
  let z := levelsOfTree H h.isConnected v
  let p := Proper.ofShellSignature s.signature hs
  let q := Proper.ofShellSignature z.signature ht
  have obs {E : Type} [Field E] (pt : Point E) (ps : pt.spectral) (py : pt.y ≠ 0) :
      pt.y*pt.D^(coreSize p)*p.independentAt pt.t pt.x pt.y =
      pt.y*pt.D^(coreSize q)*q.independentAt pt.t pt.x pt.y := by
    rw [←signature_specialization pt ps py p ls,←signature_specialization pt ps py q lt]
    have sp : p.shellSignature = s.signature := Proper.shellSignature_ofShellSignature _ hs
    have sq : q.shellSignature = z.signature := Proper.shellSignature_ofShellSignature _ ht
    rw [sp,sq,←shell_formula s,←shell_formula z,←spin_treeCentre G g u hu,←spin_treeCentre H h v hv]
    exact spinEval_eq_of_ordinaryCSFEq g h he pt.a pt.b
  have hcounter := obs counterPoint counter_spectral (by norm_num [counterPoint])
  change (1/2 : ℚ)*2^(coreSize p)*p.independentAt 0 0 (1/2) =
    (1/2 : ℚ)*2^(coreSize q)*q.independentAt 0 0 (1/2) at hcounter
  simp only [t_zero,mul_one] at hcounter
  have hn : coreSize p = coreSize q := pow_right_injective₀ (by norm_num : 0<(2:ℚ)) (by norm_num)
    (mul_left_cancel₀ (by norm_num : (1/2:ℚ) ≠ 0) hcounter)
  obtain ⟨gsp,gy,gD⟩ := generic_regular
  have hf := obs generic gsp gy
  rw [hn,generic_eval,generic_eval] at hf
  exact embed_injective (mul_left_cancel₀ (mul_ne_zero gy (pow_ne_zero _ gD)) hf)

/-- A complete ordinary-CSF-to-graph-isomorphism result for two proper
radius-three shell presentations with at least two deep branches each. -/
def treeIso_of_ordinaryCSFEq
    (ls : allLeafy (Proper.ofShellSignature _ hs)) (lt : allLeafy (Proper.ofShellSignature _ ht))
    (he : OrdinaryCSFEq G H) : G ≃g H :=
  Proper.treeIsoOfIndependentPolynomial G H g h u v hu hv hs ht
    (independentPolynomial_of_ordinaryCSFEq G H g h u v hu hv hs ht ls lt he)

end Observed

section DiameterSix

variable {V W : Type*} [Fintype V] [Fintype W]

def centre (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) : V :=
  (diameterSixCentre g d).exists.choose

omit [Fintype V] in
theorem centre_bound (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    ∀ x, G.dist x (centre G g d) ≤ 3 := (diameterSixCentre g d).exists.choose_spec

theorem deep_bound (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    2 ≤ Proper.deepCount (levelsOfTree G g.isConnected (centre G g d)).signature := by
  classical
  let s := levelsOfTree G g.isConnected (centre G g d)
  let i := treeLevelIso G g (centre G g d) (centre_bound G g d)
  rw [deepCount_eq]
  apply LevelsSteiner.two_deep_of_diameter_six
  exact (diam_eq_of_ordinaryCSFEq (LevelsSteiner.levels_is_tree s) g (ordinaryCSFEq_of_iso i)).trans d

/-- Parameters computed directly at the unique centre of a diameter-six tree. -/
def treeData (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) : Proper.Data :=
  Proper.ofShellSignature _ (deep_bound G g d)

/-- For actual diameter-six trees with a pendant leaf at each core vertex,
ordinary CSF equality (all finite alphabets) forces an unrooted isomorphism.
The target diameter is itself inferred from the ordinary CSF equality. -/
theorem proper_diameterSix (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6) (he : OrdinaryCSFEq G H)
    (hp : allLeafy (treeData G g d))
    (hq : allLeafy (treeData H h ((diam_eq_of_ordinaryCSFEq g h he).symm.trans d))) :
    Nonempty (G ≃g H) := by
  let e : H.diam = 6 := (diam_eq_of_ordinaryCSFEq g h he).symm.trans d
  exact ⟨treeIso_of_ordinaryCSFEq G H g h (centre G g d) (centre H h e)
    (centre_bound G g d) (centre_bound H h e) (deep_bound G g d) (deep_bound H h e) hp hq he⟩

end DiameterSix

end DiameterSix.ProperSpin
