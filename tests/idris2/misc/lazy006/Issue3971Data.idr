data X : Type

Y : Unit -> Type
Y MkUnit = Lazy X

comp : b = MkUnit => Y b -> ()

x : X

y : ()
y = comp x
