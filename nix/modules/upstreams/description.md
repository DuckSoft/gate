A pool groups the backends that serve the same application. Reference
its name with `proxyTo` in a [route](/gate/reference/virtual-hosts/actions/).

<!-- gate:main -->

Gate distributes requests across these endpoints in round-robin order.
The pool inherits the remaining [timeouts](/gate/reference/defaults/).
Set `hostHeader` if the backend expects a specific HTTP host.
